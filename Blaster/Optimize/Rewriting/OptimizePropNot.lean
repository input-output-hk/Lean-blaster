import Lean
import Blaster.Optimize.Rewriting.Utils

open Lean Meta
namespace Blaster.Optimize

/-- Given `ne` the operand for `Not` apply the following normalization rules:
     - When `ne := false = e`
        - return `some (true = e, e, false)`
     - When `ne := true = e`
        - return `some (false = e, e, true)`
     - Otherwise:
        - return `none`.
-/
@[always_inline, inline]
def notEqSimp? (ne : Expr) : TranslateEnvT (Option (Expr × Expr × Bool)) := do
  match eq? ne with
  | some (eq_sort, op1, op2) =>
     match op1 with
     | Expr.const ``false _ =>
         return (← mkApp3Expr ne.getAppFn eq_sort (← mkBoolTrue) op2, op2, false)
     | Expr.const ``true _ =>
         return (← mkApp3Expr ne.getAppFn eq_sort (← mkBoolFalse) op2, op2, true)
     | _ => return none
  | none => return none

/-- Given `ne` the operand for `Not`, apply the following normalization rule:
    - When `ne := 0 < e ∧ Type(a) = Nat`:
       - return `some (0 = e)`
    - When `ne := e < N ∧ Type(a) = Nat ∧ N ≠ 0`:
        - return `some "N - 1" < e`
    - When `ne := e < N ∧ Type(a) = Int`:
        - return `some "N - 1" < e`
    - When `ne := N < e ∧ Type(e) ∈ [Int, Nat]:
         - return `some e < "N + 1"`
    - Otherwise:
       - return `none`
-/
def notLTNumNorm? (ne : Expr) (restart := true) : TranslateEnvT (Option Expr) := do
  let some (_t, _i, e1, e2) := lt? ne | return none
  if isZeroNat e1 then
    if restart then setRestart
    return ← mkNatEqExpr e1 e2

  if let some n := isNatValue? e2 then
    if n != 0 then
      if restart then setRestart
      return ← mkNatLtExpr (← mkNatLitExpr (n - 1)) e1

  if let some n := isIntValue? e2 then
    if restart then setRestart
    return ← mkIntLtExpr (← mkIntLitExpr (n - 1)) e1

  if let some n := isNatValue? e1 then
    if restart then setRestart
    return ← mkNatLtExpr e2 (← mkNatLitExpr (n + 1))

  if let some n := isIntValue? e1 then
    if restart then setRestart
    return ← mkIntLtExpr e2 (← mkIntLitExpr (n + 1))

  return none

/-- Given `ne` the operand for `Not`, apply the following normalization rule:
    - When `ne := 0 = e` ∧ Type(a) = Nat:
       - return `some (0 < e)`
    - Otherwise:
       - return `none`
-/
def notEqNumNorm? (ne : Expr) (restart := true) : TranslateEnvT (Option Expr) := do
  let some (_t, e1, e2) := eq? ne | return none
  if isZeroNat e1 then
    if restart then setRestart
    mkNatLtExpr e1 e2
  else return none


/-- Apply the following simplification/normalization rules on `Not` :
     - ¬ False ==> True
     - ¬ True ==> False
     - ¬ (¬ e) ==> e (classical)
     - ¬ (false = e) ==> true = e
     - ¬ (true = e) ==> false = e
     - ¬ (0 < e) ==> (0 = e) (if Type(e) = Nat)
     - ¬ (0 = e) ==> (0 < e) (if Type(e) = Nat)
     - ¬ (e < N) ==> "N - 1" < e (if Type(e) = Nat ∧ N ≠ 0)
     - ¬ (e < N) ==> "N - 1" < e (if Type(e) = Int)
     - ¬ (N < e) ==> e < N + 1 (if Type(e) = Nat ∧ N ≠ 0)
     - ¬ (N < e) ==> e < N + 1 (if Type(e) = Int)
   Assume that f = Expr.const ``Not.
   An error is triggered if args.size ≠ 1 (i.e., only fully applied `Not` expected at this stage)
   TODO: consider additional simplification rules
-/
def optimizeNot (f : Expr) (args : Array Expr) (restart := true) : TranslateEnvT Expr := do
 if args.size != 1 then throwEnvError "optimizeNot: exactly one argument expected"
 let e := args[0]!
 if let Expr.const ``False _ := e then return (← mkPropTrue)
 if let Expr.const ``True _ := e then return (← mkPropFalse)
 if let some op := propNot? e then return op
 if let some (r, _) ← notEqSimp? e then return r
 if let some r ← notLTNumNorm? e restart then return r
 if let some r ← notEqNumNorm? e restart then return r
 mkAppExpr f e


/-- Given `ne` the operand for `Not` apply the following normalization rules:
     - When `ne := ¬ e1 ∧ ¬ e2`
        - return `e1 ∨ e2`
     - When `ne := ¬ e1 ∨ ¬ e2`
        - return `e1 ∧ e2`
     - Otherwise:
        - return `none`.
-/
def notLogicalSimp? (ne : Expr) (restart := true) : TranslateEnvT (Option Expr) := do
  match propAnd? ne with
  | some (ne1, ne2) => notPropagation? ne1 ne2 (← mkPropOrOp)
  | _ =>
    match propOr? ne with
    | some (ne1, ne2) => notPropagation? ne1 ne2 (← mkPropAndOp)
    | _ => return none

 where
   notPropagation? (ne1 : Expr) (ne2 : Expr) (op : Expr) : TranslateEnvT (Option Expr) := do
     match propNot? ne1, propNot? ne2 with
     | some e1, some e2 =>
           if restart then setRestart
           mkApp2Expr op e1 e2
     | _, _ => return none

/-- Call `optimizeNot f args` and apply the following simplification/normalization rules on `Not` :
     - ¬ (¬ e1 ∧ ¬ e2) ==> (e1 ∨ e2)
     - ¬ (¬ e1 ∨ ¬ e2) ==> (e1 ∧ e2)
   Assume that f = Expr.const ``Not.
   An error is triggered if args.size ≠ 1 (i.e., only fully applied `Not` expected at this stage)
-/
def optimizeAdvancedNot (f : Expr) (args : Array Expr) (restart := true) : TranslateEnvT Expr := do
  let e ← optimizeNot f args restart
  let some ne := propNot? e | return e
  if let some r ← notLogicalSimp? ne restart then return r
  return e


/-- Apply simplification and normalization rules on proposition `Not` formulae. -/
def optimizePropNot? (f: Expr) (args : Array Expr) : TranslateEnvT (Option Expr) := do
  match f with
  | Expr.const ``Not _ => optimizeAdvancedNot f args
  | _ => return none

end Blaster.Optimize
