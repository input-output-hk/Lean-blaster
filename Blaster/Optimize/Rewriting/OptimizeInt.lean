import Lean
import Blaster.Optimize.Rewriting.OptimizeEq
import Blaster.Optimize.Rewriting.OptimizeNat
import Blaster.Optimize.Rewriting.Utils
import Blaster.Optimize.Env

open Lean Meta
namespace Blaster.Optimize


/-- Apply the following simplification/normalization rules on `Int.neg` :
     - - (N) ==> "-" N
     - - (- n) ==> n
   Assume that f = Expr.const ``Int.neg.
   An error is triggered if args.size ≠ 1 (i.e., only fully applied `Int.neg` expected at this stage)
   TODO: consider additional simplification rules
-/
def optimizeIntNeg (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 1 then throwEnvError "optimizeIntNeg: only one argument expected"
 let op := args[0]!
 if let some n1 := isIntValue? op then return (← mkIntLitExpr (Int.neg n1))
 if let some e := intNeg? op then return e
 mkAppExpr f op


/-- Apply the following simplification/normalization rules on `Int.add` :
     - 0 + n ==> n
     - N1 + N2 ==> N1 "+" N2
     - N1 + (N2 + n) ==> (N1 "+" N2) + n
     - N1 + -(N2 + n) ==> (N1 "-" N2) + -n
     - n1 + (-n2) ==> 0 if (if n1 =ₚₜᵣ n2)
     - n1 + n2 ==> n2 + n1 (if n2 <ₒ n1)
   Assume that f = Expr.const ``Int.add.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.add` expected at this stage)

-/
def optimizeIntAdd (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntAdd: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 -- let op1 := opArgs[0]!
 -- let op2 := opArgs[1]!
 match isIntValue? op1, isIntValue? op2 with
 | some (Int.ofNat 0), _ => return op2
 | some n1, some n2 => evalBinIntOp Int.add n1 n2
 | nv1, _ =>
   if let some r ← cstAddProp? nv1 op2 then return r
   if isIntNegExprOf op2 op1 then return (← mkIntLitExpr (Int.ofNat 0))
   mkApp2Expr f op1 op2

 where
  /- Given `mv1` and `op2`,
      - return `some ((N1 "+" N2) + n)` when `mv1 := some N1 ∧ op2 := (N2 + n)`
      - return `some ((N1 "-" N2) + -n)` when `mv1 := some N1 ∧ op2 := -(N2 + n)`
     Otherwise `none`
  -/
 @[always_inline, inline]
 cstAddProp? (mv1 : Option Int) (op2 : Expr) : TranslateEnvT (Option Expr) := do
  match mv1 with
  | some n1 =>
     match (toIntCstOpExpr? op2) with
     | some (IntCstOpInfo.IntAddExpr n2 e2) =>
         setRestart
         mkApp2Expr f (← evalBinIntOp Int.add n1 n2) e2
     | some (IntCstOpInfo.IntNegAddExpr n2 e2) =>
         setRestart
         mkApp2Expr f (← evalBinIntOp Int.sub n1 n2) (← mkAppExpr (← mkIntNegOp) e2)
     | _ => return none
  | none => return none

/-- Apply the following simplification/normalization rules on `Int.mul` :
     - 0 * n ==> 0
     - 1 * n ==> n
     - -1 * n ==> -n
     - N1 * N2 ==> N1 "*" N2
     - N1 * (N2 * n) ==> (N1 "*" N2) * n
     - n * n^m ===> n ^ (m + 1)
     - n1 * n2 ==> n2 * n1 (if n2 <ₒ n1)
   Assume that f = Expr.const ``Int.mul.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.mul` expected at this stage)
-/
def optimizeIntMul (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntMul: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 match isIntValue? op1, isIntValue? op2 with
 | some (Int.ofNat 0), _ => return op1
 | some (Int.ofNat 1), _ => return op2
 | some (Int.negSucc 0), _ =>
      setRestart
      mkAppExpr (← mkIntNegOp) op2
 | some n1, some n2 => evalBinIntOp Int.mul n1 n2
 | nv1, _ =>
   if let some r ← cstMulProp? nv1 op2 then return r
   if let some r ← mulIntPowReduceExpr? op1 op2 then return r
   mkApp2Expr f op1 op2

 where
   /- Given `mv1` and `op2` return `some ((N1 "*" N2) * n)` when
      `mv1 := some N1 ∧ op2 := (N2 * n)`. Otherwise `none`
   -/
   @[always_inline, inline]
   cstMulProp? (mv1 : Option Int) (op2 : Expr) : TranslateEnvT (Option Expr) := do
    match mv1, toIntCstOpExpr? op2 with
    | some n1, some (IntCstOpInfo.IntMulExpr n2 e2) =>
        mkApp2Expr f (← evalBinIntOp Int.mul n1 n2) e2
    | _, _ => return none

   /-- Given `e1` and `e2` corresponding to the operands for `Int.mul`,
       return some e1^(m + 1) only when `e2 := e1 ^ m`
   -/
   mulIntPowReduceExpr? (e1 : Expr) (e2 : Expr) : TranslateEnvT (Option Expr) := do
    match intPow? e2 with
    | some (op1, op2) =>
       if exprEq e1 op1 then
         setRestart
         let addExpr ← mkApp2Expr (← mkNatAddOp) (← mkNatLitExpr 1) op2
         mkApp2Expr (← mkIntPowOp) e1 addExpr
       else return none
    | none => return none

/-- Given `e1` and `e2` corresponding to the operands for `Int.ediv`, `Int.tdiv` and `Int.fdiv`,
    return `some 1` only when the following conditions are satisfied:
      - e1 =ₚₜᵣ e2 ∧
      - 0 < e1 := _ ∈ hypothesisContext.hypothesisMap ∨
        e1 < 0 := _ ∈ hypothesisContext.hypothesisMap ∨
        ¬ (0 = e1) := _ ∈ hypothesisContext.hypothesisMap
    Otherwise, return none.
-/
@[always_inline, inline]
def intDivSelfReduce? (e1 : Expr) (e2 : Expr) : TranslateEnvT (Option Expr) := do
  if !(exprEq e1 e2) then return none
  if (← nonZeroIntInHyps e1)
  then mkIntLitExpr (Int.ofNat 1)
  else return none

/-- Given `e1` and `e2` corresponding to the operands for `Int.ediv`, `Int.tdiv` and `Int.fdiv`,
    return `some n` only when one of the following conditions is satisfied:
     - `e1 := m * n` ∧ e2 = m ∧
       ( 0 < m := _ ∈ hypothesisContext.hypothesisMap ∨
         m < 0 := _ ∈ hypothesisContext.hypothesisMap ∨
         ¬ (0 = m) := _ ∈ hypothesisContext.hypothesisMap ); or
     - `e1 := n * m` ∧ e2 = m ∧
        ( 0 < m := _ ∈ hypothesisContext.hypothesisMap ∨
          m < 0 := _ ∈ hypothesisContext.hypothesisMap ∨
          ¬ (0 = m) := _ ∈ hypothesisContext.hypothesisMap );
    Otherwise, return none.
-/
@[always_inline, inline]
def mulIntDivReduceExpr? (e1 : Expr) (e2 : Expr) : TranslateEnvT (Option Expr) := do
  match intMul? e1 with
  | some (op1, op2) =>
     if exprEq op1 e2 then if (← nonZeroIntInHyps e2) then return some op2
     if exprEq op2 e2 then if (← nonZeroIntInHyps e2) then return some op1
     return none
  | none => return none


/-- Given `op1` and `op2` corresponding to the operands for `Int.ediv`, `Int.tdiv` and `Int.fdiv`,
    and `f_div` the corresponding divisor operator,
    try to apply the following simplification rules:
     - n / 0 ==> 0
     - n / 1 ==> n
     - 0 / n ==> 0
     - N1 / N2 ==> N1 "/" N2
     - n / n ==> 1
         (if 0 < n := _ ∈ hypothesisContext.hypothesisMap ∨
             ¬ (0 = n) := _ ∈ hypothesisContext.hypothesisMap ∨
             n < 0 := _ ∈ hypothesisContext.hypothesisMap )
     - (m * n) / m | (n * m) / m ==> n
          (if  0 < m := _ ∈ hypothesisContext.hypothesisMap ∨
               ¬ (0 = m) := _ ∈ hypothesisContext.hypothesisMap ∨
               m < 0 := _ ∈ hypothesisContext.hypothesisMap)
-/
@[always_inline, inline]
def optimizeIntDivCommon (op1 : Expr) (op2 : Expr) (f_div: Int -> Int -> Int): TranslateEnvT (Option Expr) := do
 match isIntValue? op1, isIntValue? op2 with
 | _, some (Int.ofNat 0) => return op2
 | _, some (Int.ofNat 1)
 | some (Int.ofNat 0), _ => return op1
 | some n1, some n2 => evalBinIntOp f_div n1 n2
 | _, _ =>
   if let some r ← intDivSelfReduce? op1 op2 then return r
   if let some r ← mulIntDivReduceExpr? op1 op2 then return r
   return none

/- Given `op1` and `op2` corresponding to the operands for `Int.ediv`, `Int.tdiv` and `Int.fdiv`,
   and `f_div` the corresponding divisor operator,
     - return `some (((f_div N1 (Int.gcd N1 N2)) * n), (f_div N2 (Int.gcd N1 N2)))`
       when `op1 := (N1 * n) ∧ op2 := N2 ∧ Int.gcd N1 N2 ≠ 1
   Otherwise `none`.
   Assumes that N2 ≠ 0
-/
@[always_inline, inline]
def cstCommonDivProp?
  (op1 : Expr) (op2 : Expr) (f_div : Int -> Int -> Int) : TranslateEnvT (Option (Expr × Expr)) := do
 let some (n, e1) := intMul? op1 | return none
 match isIntValue? n, isIntValue? op2 with
 | some n1, some n2 =>
    let gcd := Int.gcd n1 n2
    if gcd == 1 then return none
    setRestart
    let mulExpr ← mkApp2Expr (← mkIntMulOp) (← evalBinIntOp f_div n1 gcd) e1
    return (mulExpr, (← evalBinIntOp f_div n2 gcd))
 | _, _ => return none


/-- Apply the following simplification/normalization rules on `Int.ediv`:
     - n / 0 ==> 0
     - n / 1 ==> n
     - 0 / n ==> 0
     - N1 / N2 ==> N1 "/ₑ" N2
     - n / n ==> 1
         (if 0 < n := _ ∈ hypothesisContext.hypothesisMap ∨
             ¬ (0 = n) := _ ∈ hypothesisContext.hypothesisMap ∨
             n < 0 := _ ∈ hypothesisContext.hypothesisMap )
     - (m * n) / m | (n * m) / m ==> n
         (if  0 < m := _ ∈ hypothesisContext.hypothesisMap ∨
              ¬ (0 = m) := _ ∈ hypothesisContext.hypothesisMap ∨
              m < 0 := _ ∈ hypothesisContext.hypothesisMap)
     - (N1 * n) / N2 ===> ((N1 "/" Int.gcd N1 N2) * n) / (N2 "/ₑ" Int.gcd N1 N2) (if N2 ≠ 0 ∧ Int.gcd N1 N2 ≠ 1)
   Assume that f = Expr.const ``Int.ediv.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.ediv` expected at this stage)
-/
def optimizeIntEDiv (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntEDiv: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 if let some r ← optimizeIntDivCommon op1 op2 Int.ediv then return r
 if let some (op1', op2') ← cstCommonDivProp? op1 op2 Int.ediv then return ← mkApp2Expr f op1' op2'
 mkApp2Expr f op1 op2

/-- Given `e1` and `e2` corresponding to the operands for `Int.emod`, `Int.fmod` and `Int.tmod`,
    return `some 0` only when one of the following conditions is satisfied:
     - e1 =ₚₜᵣ e2; or
     - `e1 := m * n` ∧ e2 = m; or
     - `e1 := n * m` ∧ e2 = m;
    Otherwise, return none.
-/
@[always_inline, inline]
def intModToZeroExpr? (e1 : Expr) (e2 : Expr) : TranslateEnvT (Option Expr) := do
  if exprEq e1 e2 then return (some (← mkIntLitExpr (Int.ofNat 0)))
  match intMul? e1 with
  | some (op1, op2) =>
     if exprEq op1 e2 || exprEq op2 e2 then return (← mkIntLitExpr (Int.ofNat 0))
     return none
  | none => return none

/--  Given `op1` and `op2` corresponding to the operands for `Int.emod`, `Int.fmod` and `Int.tmod`,
     and `f_mod` the corresponding modulo operator,
     try to apply the following simplification rules:
     - n % 0 ==> n
     - n % 1 ==> 0
     - 0 % n ==> 0
     - N1 % N2 ==> N1 "%" N2
     - (N1 * n) % N2 ==> 0 (if N1 % N2 = 0)
     - n1 % n2 ==> 0 (if n1 =ₚₜᵣ n2)
     - (m * n) % m | (n * m) % m ==> 0
-/
@[always_inline, inline]
def optimizeIntModCommon (op1 : Expr) (op2 : Expr) (f_mod: Int -> Int -> Int) : TranslateEnvT (Option Expr) := do
 match isIntValue? op1, isIntValue? op2 with
 | _, some (Int.ofNat 0) => return op1
 | _, some (Int.ofNat 1) => mkIntLitExpr (Int.ofNat 0)
 | some (Int.ofNat 0), _ => return op1
 | some n1, some n2 => evalBinIntOp f_mod n1 n2
 | _, nv2 =>
   if let some r ← cstModProp? op1 nv2 then return r
   if let some r ← intModToZeroExpr? op1 op2 then return r
   return none

 where
   /- Given `op1` and `mv2`, return `some 0`
      when `op1 := N1 * n ∧ mv2 := N2 ∧ N1 % N2 = 0`
      Otherwise `none`.
      Assumes that N2 > 0
   -/
   @[always_inline, inline]
   cstModProp? (op1 : Expr) (mv2 : Option Int) : TranslateEnvT (Option Expr) := do
   let some (n, _e1) := intMul? op1 | return none
    match isIntValue? n, mv2 with
    | some n1, some n2 =>
        if Int.emod n1 n2 == 0
        then return (← mkIntLitExpr (Int.ofNat 0))
        else return none
    | _, _ => return none

/-- Apply the following simplification/normalization rules on `Int.emod` :
     - n % 0 ==> n
     - n % 1 ==> 0
     - 0 % n ==> 0
     - N1 % N2 ==> N1 "%" N2
     - (N1 * n) % N2 ==> 0 (if N1 % N2 = 0)
     - n1 % n2 ==> 0 (if n1 =ₚₜᵣ n2)
     - (m * n) % m | (n * m) % m ==> 0
   Assume that f = Expr.const ``Int.emod.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.emod` expected at this stage)
-/

def optimizeIntEMod (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntEMod: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 if let some r ← optimizeIntModCommon op1 op2 Int.emod then return r
 mkApp2Expr f op1 op2

/-- Apply the following simplification/normalization rules on `Int.tdiv`:
     - n / 0 ==> 0
     - n / 1 ==> n
     - 0 / n ==> 0
     - N1 / N2 ==> N1 "/" N2
     - n / n ==> 1
         (if 0 < n := _ ∈ hypothesisContext.hypothesisMap ∨
             ¬ (0 = n) := _ ∈ hypothesisContext.hypothesisMap ∨
             n < 0 := _ ∈ hypothesisContext.hypothesisMap )
     - (m * n) / m | (n * m) / m ==> n
         (if  0 < m := _ ∈ hypothesisContext.hypothesisMap ∨
              ¬ (0 = m) := _ ∈ hypothesisContext.hypothesisMap ∨
              m < 0 := _ ∈ hypothesisContext.hypothesisMap)
     - (n / N1) / N2 ==> n / (N1 "*" N2) (only valid for Int.tdiv)
     - (N1 * n) / N2 ===> ((N1 "/" Int.gcd N1 N2) * n) / (N2 "/" Int.gcd N1 N2) (if N2 ≠ 0 ∧ Int.gcd N1 N2 ≠ 1)
   Assume that f = Expr.const ``Int.tdiv.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.tdiv` expected at this stage)
-/
def optimizeIntTDiv (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntTDiv: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 if let some r ← optimizeIntDivCommon op1 op2 Int.tdiv then return r
 if let some r ← cstTDivProp? op1 op2 then return r
 if let some (op1', op2') ← cstCommonDivProp? op1 op2 Int.tdiv then return ← mkApp2Expr f op1' op2'
 else mkApp2Expr f op1 op2

 where
   /- Given `op1` and `op2` corresponding to the operands for Int.tdiv,
       - return `some (n /ₑ (N1 "*" N2))` when `op1 := (n /ₑ N1) ∧ op2 := N2`
      Otherwise `none`.
      Assumes that N2 ≠ 0
   -/
   @[always_inline, inline]
   cstTDivProp? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
     let some (e1, n) := intTDiv? op1 | return none
     match isIntValue? n, isIntValue? op2 with
     | some n1, some n2 => mkApp2Expr f e1 (← evalBinIntOp Int.mul n1 n2)
     | _, _ => return none

/-- Apply the following simplification/normalization rules on `Int.tmod` :
     - n % 0 ==> n
     - n % 1 ==> 0
     - 0 % n ==> 0
     - N1 % N2 ==> N1 "%" N2
     - (N1 * n) % N2 ==> 0 (if N1 % N2 = 0)
     - n1 % n2 ==> 0 (if n1 =ₚₜᵣ n2)
     - (m * n) % m | (n * m) % m ==> 0
   Assume that f = Expr.const ``Int.tmod.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.tmod` expected at this stage)
-/

def optimizeIntTMod (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntTMod: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 if let some r ← optimizeIntModCommon op1 op2 Int.tmod then return r
 mkApp2Expr f op1 op2

/-- Apply the following simplification/normalization rules on `Int.fdiv`:
     - n / 0 ==> 0
     - n / 1 ==> n
     - 0 / n ==> 0
     - N1 / N2 ==> N1 "/" N2
     - n / n ==> 1
         (if 0 < n := _ ∈ hypothesisContext.hypothesisMap ∨
             ¬ (0 = n) := _ ∈ hypothesisContext.hypothesisMap ∨
             n < 0 := _ ∈ hypothesisContext.hypothesisMap )
     - (m * n) / m | (n * m) / m ==> n
         (if  0 < m := _ ∈ hypothesisContext.hypothesisMap ∨
              ¬ (0 = m) := _ ∈ hypothesisContext.hypothesisMap ∨
              m < 0 := _ ∈ hypothesisContext.hypothesisMap)
     - (N1 * n) / N2 ===> ((N1 "/" Int.gcd N1 N2) * n) / (N2 "/" Int.gcd N1 N2) (if N2 ≠ 0 ∧ Int.gcd N1 N2 ≠ 1)
   Assume that f = Expr.const ``Int.fdiv.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.fdiv` expected at this stage)
-/
def optimizeIntFDiv (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntFDiv: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 if let some r ← optimizeIntDivCommon op1 op2 Int.fdiv then return r
 if let some (op1', op2') ← cstCommonDivProp? op1 op2 Int.fdiv then return ← mkApp2Expr f op1' op2'
 mkApp2Expr f op1 op2

/-- Apply the following simplification/normalization rules on `Int.fmod` :
     - n % 0 ==> n
     - n % 1 ==> 0
     - 0 % n ==> 0
     - N1 % N2 ==> N1 "%" N2
     - (N1 * n) % N2 ==> 0 (if N1 % N2 = 0)
     - n1 % n2 ==> 0 (if n1 =ₚₜᵣ n2)
     - (m * n) % m | (n * m) % m ==> 0
   Assume that f = Expr.const ``Int.fmod.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.fmod` expected at this stage)
-/

def optimizeIntFMod (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntFMod: exactly two arguments expected"
 let op1 := args[0]!
 let op2 := args[1]!
 if let some r ← optimizeIntModCommon op1 op2 Int.fmod then return r
 mkApp2Expr f op1 op2


/-- Return `some e` if `n := Int.neg (Int.ofNat e)`. Otherwise return `none`. -/
@[always_inline, inline]
def intNegOfNat? (n : Expr) : Option Expr :=
  match intNeg? n with
  | some e => e.app1? ``Int.ofNat
  | none => none

/-- Apply the following simplification rules on `Int.toNat` :
     - Int.toNat N1 ===> "Int.toNat" N1
     - Int.toNat (Int.ofNat e) ===> e
     - Int.toNat (Int.neg (Int.ofNat e)) ===> 0
   Assume that f = Expr.const ``Int.toNat.
   An error is triggered if args.size ≠ 1.
-/
def optimizeIntToNat (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 1 then throwEnvError "optimizeIntToNat: only one argument expected"
 let op := args[0]!
 if let some n := isIntValue? op then return (← mkNatLitExpr (Int.toNat n))
 if let some e := op.app1? ``Int.ofNat then return e
 if let some .. := intNegOfNat? op then return (← mkNatLitExpr 0)
 mkAppExpr f op

/-- Normalize `Int.negSucc n` to `Int.neg (Int.ofNat (1 + n))` only when `n` is not a constant value.
    An error is triggered if args.size ≠ 1.
    Assume that f = Expr.const ``Int.negSucc.
    NOTE: This rule is still required here to avoid normalizationg Int.negSucc when `n`
    is a constant value.
--/
def optimizeIntNegSucc (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 1 then throwEnvError "optimizeIntNegSucc: only one argument expected"
 let op := args[0]!
 if isNatValue op then return ← mkAppExpr f op
 setRestart
 let addExpr ← mkApp2Expr (← mkNatAddOp) (← mkNatLitExpr 1) args[0]!
 let intExpr ← mkAppExpr (← mkIntOfNat) addExpr
 mkAppExpr (← mkIntNegOp) intExpr

/-- Apply the following simplification/normalization rules on `Int.pow` :
     - n ^ 0 ==> 1
     - N1 ^ N2 ==> N1 "^" N2
   Assume that f = Expr.const ``Int.pow.
   An error is triggered when args.size ≠ 2 (i.e., only fully applied `Int.pow` expected at this stage)

-/
def optimizeIntPow (f : Expr) (args : Array Expr) : TranslateEnvT Expr := do
 if args.size != 2 then throwEnvError "optimizeIntPow: exactly two arguments expected"
 let op1 := args[0]! -- int argument
 let op2 := args[1]! -- nat argument
 match isIntValue? op1, isNatValue? op2 with
 | _, some 0 => return (← mkIntLitExpr (Int.ofNat 1))
 | some n1, some n2 => mkIntLitExpr (Int.pow n1 n2)
 | _, _ => mkApp2Expr f op1 op2

/-! ### Ceiling division -/

private def subOne? (e : Expr) : Option Expr := do
 let (offset, x) ← intAdd? e
 guard (isIntValue? offset == some (-1))
 return x

/-- Recover x from (x + d) - 1, (x - 1) + d or x + (d - 1).
    Addition moves literals to the left and may already have folded d - 1. -/
private def shiftedNumerator? (n d : Expr) : Option Expr := do
 let (a, b) ← intAdd? n
 if let some k := isIntValue? d then
   guard (isIntValue? a == some (k - 1))
   return b
 if let some sum := subOne? n then
   let (u, v) ← intAdd? sum
   if exprEq u d then return v
   if exprEq v d then return u
 if exprEq a d then return ← subOne? b
 if exprEq b d then return ← subOne? a
 if let some x := subOne? a then
   if exprEq x d then return b
 if let some x := subOne? b then
   if exprEq x d then return a
 none

/-- Normalize the negated numerator of a ceiling division. Keep differences
    and products in the same form as subtraction and multiplication. -/
private def negateNumerator (e : Expr) : TranslateEnvT Expr := do
 let neg ← mkIntNegOp
 if let some (a, b) := intAdd? e then
   if let some x := intNeg? b then return ← mkApp2Expr (← mkIntAddOp) x (← mkAppExpr neg a)
   if let some x := intNeg? a then return ← mkApp2Expr (← mkIntAddOp) x (← mkAppExpr neg b)
 if let some (a, b) := intMul? e then
   if let some x := intNeg? b then return ← mkApp2Expr (← mkIntMulOp) a x
   if let some x := intNeg? a then return ← mkApp2Expr (← mkIntMulOp) x b
 mkAppExpr neg e

/-- A negative numerator divided by a positive denominator rounds down to
    at most -1. This also handles a ceiling used as the next divisor. -/
private def positiveDivisor (e : Expr) : TranslateEnvT Bool := do
 if ← gtZeroIntInHyps e then return true
 let some q := intNeg? e | return false
 let some (n, d) := q.app2? ``Int.fdiv | return false
 unless ← gtZeroIntInHyps d do return false
 if ← ltZeroIntInHyps n then return true
 let some (a, b) := intAdd? n | return false
 if let some x := intNeg? b then return ← hypMapContains (← mkIntLtExpr a x)
 if let some x := intNeg? a then return ← hypMapContains (← mkIntLtExpr b x)
 return false

/-- Apply the following simplification/normalization rules on `Int.add` and `Int.fdiv`
    when `0 < d` is known:
     - 1 + Int.fdiv (x - 1) d ==> -(Int.fdiv (-x) d)
     - Int.fdiv (x + d - 1) d ==> -(Int.fdiv (-x) d)
   The second rule also matches (x - 1) + d and x + (d - 1) in the numerator.
   Knowing only that d ≠ 0 is insufficient.
-/
private def optimizeCeilDiv (e : Expr) : TranslateEnvT Expr := do
 let some (x, d) := operands? e | return e
 unless ← positiveDivisor d do return e
 setRestart
 let div ← mkApp2Expr (← mkIntFDivOp) (← negateNumerator x) d
 mkAppExpr (← mkIntNegOp) div
 where
   operands? (e : Expr) : Option (Expr × Expr) := do
     if let some (one, q) := intAdd? e then
       guard (isIntValue? one == some 1)
       let (n, d) ← q.app2? ``Int.fdiv
       return (← subOne? n, d)
     let (n, d) ← e.app2? ``Int.fdiv
     return (← shiftedNumerator? n d, d)

/-- Apply simplification/normalization rules on `Int` operators.
-/
@[always_inline, inline]
def optimizeInt? (f : Expr) (args : Array Expr) : TranslateEnvT (Option Expr) := do
  let Expr.const n _ := f | return none
  match n with
  | ``Int.add => optimizeCeilDiv (← optimizeIntAdd f args)
  | ``Int.mul => optimizeIntMul f args
  | ``Int.neg => optimizeIntNeg f args
  | ``Int.toNat => optimizeIntToNat f args
  | ``Int.ediv => optimizeIntEDiv f args
  | ``Int.emod => optimizeIntEMod f args
  | ``Int.tdiv => optimizeIntTDiv f args
  | ``Int.tmod => optimizeIntTMod f args
  | ``Int.fdiv => optimizeCeilDiv (← optimizeIntFDiv f args)
  | ``Int.fmod => optimizeIntFMod f args
  | ``Int.pow => optimizeIntPow f args
  | _=> return none

end Blaster.Optimize
