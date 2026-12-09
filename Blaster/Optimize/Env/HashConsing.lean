import Lean
import Blaster.Optimize.Env.ExprBuilder

open Lean Meta Blaster.Data.HashSet Blaster.Data.HashMap

namespace Blaster.Optimize

abbrev InstCache := HashMap InstKey Expr

/-- Perform the following normalization on `l`
    - When `l := .mvar m`
       - When `some l := getLevelMVarAssignmentExp (← getMCtx) m`
          - return l
       - Otherwise
          - return ⊥
    - When `l := .succ l'`
        - return .succ (← normLevel l')
    - When `l := .max l1 l2`
        let r1 ← normLevel l1
        let r2 ← normLevel l2
        - When `r1 < r2`
           - return .max r1 r2
        - Otherwise
           - return .max r2 r1
    - When `l := .imax l1 l2`
        - return .imax (← normLevel l1) (← normLevel l2)
    - Otherwise
        - return `l`
-/
partial def normLevelAux (l : Level) : TranslateEnvT Level := do
 match l with
 | .mvar m =>
      let some l := getLevelMVarAssignmentExp (← getMCtx) m
        | throwEnvError "normLevel: level assignment expected for meta variables {reprStr m}"
      normLevelAux l
 | .succ l' =>
      let r ← normLevelAux l'
      if levelEq r l' then return l else return .succ r
 | .max l1 l2 =>
      let r1 ← normLevelAux l1
      let r2 ← normLevelAux l2
      let m := if r1.normLt r2 then Level.max r1 r2 else Level.max r2 r1
      return m
 | .imax l1 l2 =>
      let r1 ← normLevelAux l1
      let r2 ← normLevelAux l2
      if levelEq r1 l1 && levelEq r2 l2 then return l else return .imax r1 r2
 | _ => return l -- case for .param and .zero

def normLevel (l : Level) : TranslateEnvT Level :=
  return (← normLevelAux l).normalize

/-- Normalize each level in `xs`, returning `xs` itself (no reallocation)
    when no level changes — the common case when no level mvars are present. -/
partial def normLevels (xs : List Level) : TranslateEnvT (List Level) := do
  match xs with
  | [] => return xs
  | x :: rest =>
      let x' ← normLevel x
      let rest' ← normLevels rest
      if levelEq x' x && levelsEq rest' rest then return xs
      else return x' :: rest'

inductive HashConsStack where
  | WaitAppFun (e a : Expr)
  | WaitAppArg (e f : Expr)
  | WaitForallType (e b : Expr)
  | WaitForallBody (e t : Expr)
  | WaitLambdaType (e b : Expr)
  | WaitLambdaBody (e t : Expr)
  | WaitLetType (e v b : Expr)
  | WaitLetValue (e t b : Expr)
  | WaitLetBody (e t v : Expr)
  | WaitMData (e : Expr)
  | WaitProjExpr (e : Expr)
deriving Repr

@[always_inline, inline]
def saveHashCons (old : Expr) (new : Expr) : TranslateEnvT Expr := do
  if exprEq old new then
    updateHashConsCache old
    return old
  else return new


private unsafe def hashconsAux (cur : Expr) (isResult : Bool) (stk : Array HashConsStack) : TranslateEnvT Expr := do
  if isResult then
    if stk.usize > 0 then
      let topIdx := stk.usize - 1
      let next := stk.uget topIdx lcProof
      match next with
      | .WaitAppFun e a =>
           let stk := stk.uset topIdx (.WaitAppArg e cur) lcProof
           hashconsAux a false stk
      | .WaitAppArg e f =>
           let r' ← saveHashCons e (← e.updateAppExpr! f cur)
           hashconsAux r' true stk.pop
      | .WaitForallType e b =>
           let stk := stk.uset topIdx (.WaitForallBody e cur) lcProof
           hashconsAux b false stk
      | .WaitForallBody e t =>
           let r' ← saveHashCons e (← e.updateForallExpr! t cur)
           hashconsAux r' true stk.pop
      | .WaitLambdaType e b =>
           let stk := stk.uset topIdx (.WaitLambdaBody e cur) lcProof
           hashconsAux b false stk
      | .WaitLambdaBody e t =>
           let r' ← saveHashCons e (← e.updateLambdaExpr! t cur)
           hashconsAux r' true stk.pop
      | .WaitLetType e v b =>
           let stk := stk.uset topIdx (.WaitLetValue e cur b) lcProof
           hashconsAux v false stk
      | .WaitLetValue e t b =>
           let stk := stk.uset topIdx (.WaitLetBody e t cur) lcProof
           hashconsAux b false stk
      | .WaitLetBody e t v =>
           let r' ← saveHashCons e (← e.updateLetExpr! t v cur)
           hashconsAux r' true stk.pop
      | .WaitMData e =>
           let r' ← saveHashCons e (← e.updateMDataExpr! cur)
           hashconsAux r' true stk.pop
      | .WaitProjExpr e =>
           let r' ← saveHashCons e (← e.updateProjExpr! cur)
           hashconsAux r' true stk.pop
    else return cur
  else
    let cached := (← get).optEnv.hashConsCache.getD cur instCacheMiss
    if !exprEq cached.expr instCacheMiss then hashconsAux cached.expr true stk
    else
       match cur with
       | .const n xs =>
           let ls ← normLevels xs
           if levelsEq ls xs then
             updateHashConsCache cur
             hashconsAux cur true stk
           else
             let cur' := Expr.const n ls
             let cached := (← get).optEnv.hashConsCache.getD cur' instCacheMiss
             if !exprEq cached.expr instCacheMiss
             then hashconsAux cached.expr true stk
             else
               updateHashConsCache cur'
               hashconsAux cur' true stk
       | .mvar .. =>
           let some v ← getExprMVarAssignment? cur.mvarId!
             | throwEnvError "hashconsAux: assignment expected for meta variable {reprStr cur} !!!"
           hashconsAux v false stk
       | .bvar .. | .fvar .. | .sort .. | .lit .. =>
           updateHashConsCache cur
           hashconsAux cur true stk
       | .app f a =>
            let stk := stk.push (.WaitAppFun cur a)
            hashconsAux f false stk
       | .letE _ t v b _ =>
            let stk := stk.push (.WaitLetType cur v b)
            hashconsAux t false stk
       | .forallE _ t b _ =>
            let stk := stk.push (.WaitForallType cur b)
            hashconsAux t false stk
       | .lam _ t b _ =>
            let stk := stk.push (.WaitLambdaType cur b)
            hashconsAux t false stk
       | .mdata _ b =>
            let stk := stk.push (.WaitMData cur)
            hashconsAux b false stk
       | .proj _ _ b =>
            let stk := stk.push (.WaitProjExpr cur)
            hashconsAux b false stk

/-- Apply hashconsing on an expression.
    Normalization on Level is also performed for const expression.
    MVar instantiation is also performed.
-/
@[always_inline, inline]
def hashcons (e : Expr) : TranslateEnvT Expr :=
  unsafe hashconsAux e false (Array.emptyWithCapacity e.approxDepth.toNat)

@[always_inline, inline]
def getMVarAssignment! (mvar : Expr) : TranslateEnvT Expr := do
 match ← getExprMVarAssignment? mvar.mvarId! with
 | some v => hashcons v
 | none => throwEnvError "getMVarAssignment!: assignment expected for meta variable {reprStr mvar} !!!"

@[always_inline, inline]
def getMVarValue (mvar : Expr) : TranslateEnvT Expr := do
  let val := (← get).optEnv.mAssignments.getD mvar instCacheMiss
  if !exprEq val instCacheMiss then return val -- expr in mAssignments already hashcons
  else getMVarAssignment! mvar

@[always_inline, inline]
def getEnvMVarValue! (mvar : Expr) (mAssignments : MVarAssignments) : Expr :=
  let val := mAssignments.getD mvar instCacheMiss
  if !exprEq val instCacheMiss then val
  else panic! "getEnvMVarValue!: assignment expected for meta variable {reprStr mvar} !!!"

@[always_inline, inline]
def getEnvMVarValue' (mvar : Expr) (mAssignments : MVarAssignments) : Expr :=
  let val := mAssignments.getD mvar instCacheMiss
  if !exprEq val instCacheMiss then val -- expr in mAssignments already hashcons
  else mvar

@[always_inline, inline]
def getEnvMVarValue (mvar : Expr) : TranslateEnvT Expr :=
  return getEnvMVarValue' mvar (← get).optEnv.mAssignments

end Blaster.Optimize
