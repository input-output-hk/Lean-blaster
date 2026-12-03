import Lean
import Blaster.Optimize.Hypotheses

open Lean Meta
namespace Blaster.Optimize

/-- Return `true` when `e` corresponds to the one nat literal. -/
def isOneNat (e : Expr) : Bool :=
  match isNatValue? e with
  | some 1 => true
  | _ => false

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some False` when `op1 := N + e ∧ op2 := e ∧ N > 0 ∧ Type(N) = Int`
      - return `some True` when `op1 := N + e ∧ op2 := e ∧ N < 0 ∧ Type(N) = Int`
      - return `some False` when `op1 := a + b ∧ op2 := a ∧ Type(N) = Int ∧ geqZeroIntInHyps b`
      - return `some False` when `op1 := b + a ∧ op2 := a ∧ Type(N) = Int ∧ geqZeroIntInHyps b`
      - return `some True` when `op1 := a + b ∧ op2 := a ∧ Type(N) = Int ∧ ltZeroIntInHyps b`
      - return `some True` when `op1 := b + a ∧ op2 := a ∧ Type(N) = Int ∧ ltZeroIntInHyps b`
    Otherwise `none`.
-/
def intRelLeftReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := intAdd? op1 | return none
 match isIntValue? e1 with
 | some n =>
    if !(exprEq e2 op2) then return none
    if n > 0
    then return ← mkPropFalse
    else return ← mkPropTrue
 | none =>
     if exprEq e1 op2 then
       if ← geqZeroIntInHyps e2 then return ← mkPropFalse
       if ← ltZeroIntInHyps e2 then return ← mkPropTrue
     if exprEq e2 op2 then
       if ← geqZeroIntInHyps e1 then return ← mkPropFalse
       if ← ltZeroIntInHyps e1 then return ← mkPropTrue
     return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some True` when `op1 := e ∧ op2 := N + e ∧ N > 0 ∧ Type(N) = Int`
      - return `some False` when `op1 := e ∧ op2 := N + e ∧ N < 0 ∧ Type(N) = Int`
      - return `some False` when `op1 := a ∧ op2 := a + b ∧ Type(a) = Int ∧ leqZeroIntInHyps b`
      - return `some False` when `op1 := a ∧ op2 := b + a ∧ Type(a) = Int ∧ leqZeroIntInHyps b`
      - return `some True` when `op1 := a ∧ op2 := a + b ∧ Type(a) = Int ∧ gtZeroIntInHyps b`
      - return `some True` when `op1 := a ∧ op2 := b + a ∧ Type(a) = Int ∧ gtZeroIntInHyps b`
    Otherwise `none`.
-/
def intRelRightReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := intAdd? op2 | return none
 match (isIntValue? e1) with
 | some n =>
      if !(exprEq e2 op1) then return none
      if n > 0
      then return ← mkPropTrue
      else return ← mkPropFalse
 | none =>
      if exprEq e1 op1 then
        if ← leqZeroIntInHyps e2 then return ← mkPropFalse
        if ← gtZeroIntInHyps e2 then return ← mkPropTrue
      if exprEq e2 op1 then
        if ← leqZeroIntInHyps e1 then return ← mkPropFalse
        if ← gtZeroIntInHyps e1 then return ← mkPropTrue
      return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some False` when `op1 := a + b ∧ op2 := a ∧ Type(a) = Nat`
      - return `some False` when `op1 := b + a ∧ op2 := a ∧ Type(a) = Nat`
    Otherwise `none`.
-/
def natRelLeftReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := natAdd? op1 | return none
 if (exprEq e1 op2) then return ← mkPropFalse
 if (exprEq e2 op2) then return ← mkPropFalse
 return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some True` when `op1 := e ∧ op2 := N + e ∧ N > 0 ∧ Type(N) = Nat`
      - return `some False` when `op1 := a ∧ op2 := a + b ∧ Type(a) = Nat ∧ eqZeroNatInHyps b`
      - return `some False` when `op1 := a ∧ op2 := b + a ∧ Type(a) = Nat ∧ eqZeroNatInHyps b`
      - return `some True` when `op1 := a ∧ op2 := a + b ∧ Type(a) = Nat ∧ gtZeroNatInHyps b`
      - return `some True` when `op1 := a ∧ op2 := b + a ∧ Type(a) = Nat ∧ gtZeroNatInHyps b`
    Otherwise `none`.
-/
def natRelRightReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := natAdd? op2 | return none
 match isNatValue? e1 with
 | some n =>
      if (exprEq e2 op1) then if n > 0 then return ← mkPropTrue
      return none
 | none =>
      if (exprEq e1 op1) then
        if ← eqZeroNatInHyps e2 then return ← mkPropFalse
        if ← gtZeroNatInHyps e2 then return ← mkPropTrue
      if (exprEq e2 op1) then
        if ← eqZeroNatInHyps e1 then return ← mkPropFalse
        if ← gtZeroNatInHyps e1 then return ← mkPropTrue
      return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some (N1 "<" N2)` when `op1 := N1 ∧ op2 := N2 ∧ Type(op1) = Nat`
      - return `some (N1 "<" N2)` when `op1 := N1 ∧ op2 := N2 ∧ Type(op1) = Int`
      - return `some (S1 "<" S2)` when `op1 := S1 ∧ op2 := S2 ∧ Type(op1) = String`
    NOTE: This function need to be updated each time we are opacifying other Lean inductive types.
    Otheriwse `none`.
-/
def cstLT? (op1 : Expr) (op2 : Expr) : Option Bool :=
 match op1 with
 | Expr.lit (Literal.natVal n1) =>
    if let Expr.lit (Literal.natVal n2) := op2
    then some $ Nat.blt n1 n2
    else none
 | Expr.lit (Literal.strVal s1) =>
    if let Expr.lit (Literal.strVal s2) := op2
    then some $ s1 < s2
    else none
 | _ =>
   if let some n1 := isIntValue? op1 then
     if let some n2 := isIntValue? op2
     then some $ n1 < n2
     else none
   else none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some (N1 "<" N2)` when `op1 := N1 ∧ op2 := N2 ∧ Type(op1) = Nat`
      - return `some (N1 "<" N2)` when `op1 := N1 ∧ op2 := N2 ∧ Type(op1) = Int`
      - return `some (S1 "<" S2)` when `op1 := S1 ∧ op2 := S2 ∧ Type(op1) = String`
    NOTE: This function need to be updated each time we are opacifying other Lean inductive types.
    Otheriwse `none`.
-/
def cstLTProp? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) :=
  if let some b := cstLT? op1 op2
  then mkPropLit b
  else return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some ¬ (b < op1)` when `op2 := 1 + b ∧ Type(op1) = Int`
    Otherwise `none`.
-/
def intLtNorm? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := intAdd? op2 | return none
 let some 1 := isIntValue? e1 | return none
 setRestart
 mkAppExpr (← mkPropNotOp) (← mkIntLtExpr e2 op1)

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`, perform the following:
      - When `op1 := 0` ∧ op2 := -b ∧ Type(op1) = Int`
         - return `some b < 0`
      - When `op1 := -b` ∧ op2 := 0 ∧ Type(op1) = Int`
         - return `some 0 < b`
      - Otherwise
          - return `none`.
-/
def intZeroLtNorm? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 if let some 0 := isIntValue? op1 then
   if let some op2' := intNeg? op2 then
     setRestart
     return ← mkIntLtExpr op2' op1
 if let some 0 := isIntValue? op2 then
   if let some op1' := intNeg? op1 then
     setRestart
     return ← mkIntLtExpr op2 op1'
 return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some True` when `op1 := 0` and `op2 := x + y` and `geqZeroIntInHyps x` and `gtZeroIntInHyps y`
      - return `some True` when `op1 := 0` and `op2 := x + y` and `gtZeroIntInHyps x` and `geqZeroIntInHyps y`
      - return `some False` when `op1 := 0` and `op2 := x + y` and `leqZeroIntInHyps x` and `ltZeroIntInHyps y`
      - return `some False` when `op1 := 0` and `op2 := x + y` and `ltZeroIntInHyps x` and `leqZeroIntInHyps y`

      - return `some False` when `op1 := x + y` and `op2 := 0` and `geqZeroIntInHyps x` and `gtZeroIntInHyps y`
      - return `some False` when `op1 := x + y` and `op2 := 0` and `gtZeroIntInHyps x` and `geqZeroIntInHyps y`
      - return `some True` when `op1 := x + y` and `op2 := 0` and `leqZeroIntInHyps x` and `ltZeroIntInHyps y`
      - return `some True` when `op1 := x + y` and `op2 := 0` and `ltZeroIntInHyps x` and `leqZeroIntInHyps y`

    Otherwise `none`
-/
def intZeroLtSum? (op1 op2 : Expr) : TranslateEnvT (Option Expr) := do
  match isIntValue? op1, isIntValue? op2, intAdd? op1, intAdd? op2 with
  | some 0, _, _, some (e1, e2) =>
      if (← geqZeroIntInHyps e1 <&&> gtZeroIntInHyps e2) then return (← mkPropTrue)
      if (← gtZeroIntInHyps e1 <&&> geqZeroIntInHyps e2) then return (← mkPropTrue)
      if (← leqZeroIntInHyps e1 <&&> ltZeroIntInHyps e2) then return (← mkPropFalse)
      if (← ltZeroIntInHyps e1 <&&> leqZeroIntInHyps e2) then return (← mkPropFalse)
      return none
  | _, some 0, some (e1, e2), _ =>
      if (← geqZeroIntInHyps e1 <&&> gtZeroIntInHyps e2) then return (← mkPropFalse)
      if (← gtZeroIntInHyps e1 <&&> geqZeroIntInHyps e2) then return (← mkPropFalse)
      if (← leqZeroIntInHyps e1 <&&> ltZeroIntInHyps e2) then return (← mkPropTrue)
      if (← ltZeroIntInHyps e1 <&&> leqZeroIntInHyps e2) then return (← mkPropTrue)
      return none
  | _, _, _, _ => return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`:
      - return `some ¬ (b < op1)` when `op2 := 1 + b ∧ Type(a) = Nat`
    Otherwise `none`.
-/
def natLtNorm? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := natAdd? op2 | return none
 let some 1 := isNatValue? e1 | return none
 setRestart
 mkAppExpr (← mkPropNotOp) (← mkNatLtExpr e2 op1)


/-- Given `op1` and `op2` corresponding to the operands for `LT.lt` such that,
     `op1 := N1 + a`, `op2 := N2` and Type(a) = Nat`:
       - return `some False` when `N2 ≤ N1`
       - return `some a < N2 "-" N1` when `N2 > N1`
    Otherwise `none`.
-/
def addNatLeftLtReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := natAdd? op1 | return none
 let some n2 := isNatValue? op2 | return none
 let some n1 := isNatValue? e1 | return none
 if n2 ≤ n1 then mkPropFalse
 else
   setRestart -- restart necessary to cache new expression
   mkNatLtExpr e2 (← evalBinNatOp Nat.sub n2 n1)

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt` such that,
     `op1 := N1`, `op2 := N2 + a` and Type(a) = Nat`:
       - return `some True` when `N1 < N2`
       - return `some N1 "-" N2 < a` when `N1 ≥ N2`
    Otherwise `none`.
-/
def addNatRightLtReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := natAdd? op2 | return none
 let some n1 := isNatValue? op1 | return none
 let some n2 := isNatValue? e1 | return none
 if n1 < n2 then mkPropTrue
 else
   setRestart -- restart necessary to cache new expression
   mkNatLtExpr (← evalBinNatOp Nat.sub n1 n2) e2


/-- Given `op1` and `op2` corresponding to the operands for `LT.lt` such that,
     `op1 := N1 + a`, `op2 := N2` and Type(a) = Int`:
       - return `some a < N2 "-" N1`
    Otherwise `none`.
-/
def addIntLeftLtReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := intAdd? op1 | return none
 let some n2 := isIntValue? op2 | return none
 let some n1 := isIntValue? e1 | return none
 setRestart -- restart necessary to cache new expression
 mkIntLtExpr e2 (← evalBinIntOp Int.sub n2 n1)

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt` such that,
     `op1 := N1`, `op2 := N2 + a` and Type(a) = Int`:
       - return `some N1 "-" N2 < a`
    Otherwise `none`.
-/
def addIntRightLtReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
 let some (e1, e2) := intAdd? op2 | return none
 let some n1 := isIntValue? op1 | return none
 let some n2 := isIntValue? e1 | return none
 setRestart -- restart necessary to cache new expression
 mkIntLtExpr (← evalBinIntOp Int.sub n1 n2) e2

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`,
    return `true` only when the following conditions are satisfied:
      - `op1 := N` ∧
      - `op2 < N := _ ∈ hypothesisContext.hypothesisMap` ∧
      - `Type(op2) ∈ [Nat, Int]`
-/
def predCstLTInHyp (op1 : Expr) (op2 : Expr) : TranslateEnvT Bool := do
 if isNatValue op1 then
    hypMapContains (← mkNatLtExpr op2 op1)
 else if isIntValue op1 then hypMapContains (← mkIntLtExpr op2 op1)
 else return false

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`,
    perform the following:
      - When `op1 := N ∧ op2 := Int.neg (Int.ofNat e) ∧ N ≥ 0`
           - return `some False`
      - When `op1 := N ∧ op2 := Int.neg e ∧ N < 0`
           - return `some e < "(Int.neg N)"`
      - When `op1 := Int.neg (Int.ofNat e) ∧ op2 := N ∧ N > 0`
           - return `some True`
      - When `op1 : = Int.neg e ∧ op2 := N ∧ N < 0`
           - return `some "(Int.neg N)" < e`
      - Otherwise:
           - return `none`

-/
def isIntNegLtReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
  if let some n := isIntValue? op1 then
    if let some e := intNeg? op2 then
     if n < 0 then
        setRestart
        return ← mkIntLtExpr e (← mkIntLitExpr (Int.neg n))
     else if isIntOfNat e then return ← mkPropFalse

  if let some n := isIntValue? op2 then
    if let some e := intNeg? op1 then
      if n == 0 then return none
      else if n < 0 then
        setRestart
        return ← mkIntLtExpr (← mkIntLitExpr (Int.neg n)) e
      else if isIntOfNat e then return ← mkPropTrue
  return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`
      - return `some True` when `op1 := 0` ∧ op2 := x + y ∧ nonZeroNatInHyps x ∨ nonZeroNatInHyps y`
    Otherwise `none`.
-/
def natZeroLtSumReduce? (op1 op2 : Expr) : TranslateEnvT (Option Expr) := do
  let some (e1, e2) := natAdd? op2 | return none
  match isNatValue? op1 with
  | some 0 =>
      if ← nonZeroNatInHyps e1 then return ← mkPropTrue
      if ← nonZeroNatInHyps e2 then return ← mkPropTrue
      return none
  | _ => return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`, perform the following:
     - When `op1 := n.log2 ∧ op2 := n`
          - return `some 0 < n`
     - When `op1 := n.log2 ∧ op2 := N ∧ N ≠ 0`
        - return `some n < "2 ^ N"`
     - When `op1 := n.log2 ∧ (nonZeroNatInHyps n ∨ nonZeroNatInHyps op2)`
         - return `some n < 2 ^ op2`
     - When `op1 := n ∧ op2 := n.log2`
          - return `some False`
     - When `op1 := k ∧ op2 := n.log2`
          - return `some ¬ (n < 2 ^ (1 + k))`

-/
def natLogLtReduce? (op1 op2 : Expr) : TranslateEnvT (Option Expr) := do
  if let some n := natLog2? op1 then
    if exprEq n op2 then
      setRestart
      return ← mkNatLtExpr (← mkNatLitExpr 0) n
    if let some x := isNatValue? op2
    then
      if x != 0 then
        setRestart
        return ← mkNatLtExpr n (← mkNatLitExpr (Nat.pow 2 x))
    if ← nonZeroNatInHyps n <||> nonZeroNatInHyps op2 then
      setRestart
      return ← mkNatLtExpr n (← mkApp2Expr (← mkNatPowOp) (← mkNatLitExpr 2) op2)

  if let some n := natLog2? op2 then
    if exprEq n op1 then
       return ← mkPropFalse
    else
      setRestart
      let addExpr ← mkApp2Expr (← mkNatAddOp) (← mkNatLitExpr 1) op1
      let powExpr ← mkApp2Expr (← mkNatPowOp) (← mkNatLitExpr 2) addExpr
      let ltExpr ← mkNatLtExpr n powExpr
      return ← mkAppExpr (← mkPropNotOp) ltExpr

  return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`, perform the following:
     - When `op1 := n ∧ op2 := 2 ^ (N + n.log2) ∧ N ≠ 0`
          - return `some True`
     - When `op1 := n ∧ op2 := 2 ^ n.log2 ∧ nonZeroNatInHyps op1`
         - return `some False`
-/
def natPowLogLtReduce? (op1 op2 : Expr) : TranslateEnvT (Option Expr) := do
  if let some (a, b) := natPow? op2 then
    match isNatValue? a with
    | some 2 =>
       if let some n := natLog2? b then
         if exprEq n op1 then
           if ← nonZeroNatInHyps op1 then
             return ← mkPropFalse
       if let some (x, y) := natAdd? b then
         if let some nx := isNatValue? x then
           if let some n := natLog2? y then
             if exprEq n op1 && nx != 0 then
               return ← mkPropTrue
       return none
    | _ => return none
  else return none

/-- Given `op1` and `op2` corresponding to the operands for `LT.lt`, perform the following:
     - When `op1 := n ∧ op2 := N ^ n ∧ N ≠ 0`
          - return `some True`
     - Otherwise:
          - return `none`
    NOTE: We can extend rule afterwards to consider x ^ n and 1 < x is in HypothesisMap
-/
def natPowLtReduce? (op1 op2 : Expr) : TranslateEnvT (Option Expr) := do
  if let some (a, b) := natPow? op2 then
    if exprEq b op1 then
      if let some n := isNatValue? a then
        if n != 0 then return some (← mkPropTrue)
  return none

/-- Apply the following simplification/normalization rules on `LT.lt` :
     - e1 < e2 ==> False (if e1 =ₚₜᵣ e2)
     - e < 0 ==> False (if Type(e) = Nat)
     - 0 < -e ==> e < 0 (if Type(e) = Int)
     - -e < 0 ==> 0 < e (if Type(e) = Int)
     - N1 < N2 ==> N1 "<" N2
     - N < e ==> False (if e < N := _ ∈ hypothesisContext.hypothesisMap ∧ Type(e) ∈ [Nat, Int])
     - N < Int.neg (Int.ofNat e) ==> False (if N ≥ 0)
     - N < Int.neg e ==> e < "(Int.neg N)" (if N < 0)
     - Int.neg (Int.ofNat e) < N ==> True (if N > 0)
     - Int.neg e < N ==> "(Int.neg N)" < e (if N < 0)
     - e < 1 ==> 0 = e (if Type(e) = Nat)
     - Int.neg e1 < Int.neg e2 ==> e2 < e1
     - Int.ofNat e1 < Int.ofNat e2 ==> e1 < e2
     - a + b < a | b + a < a ==> False (if Type(a) = Nat)
     - N + e < e ==> False (if N > 0 ∧ Type(e) = Int)
     - N + e < e ==> True (if N < 0 ∧ Type(e) = Int)
     - a + b < a | b + a < a ==> False (if Type(a) = Int ∧ geqZeroIntInHyps b)
     - a + b < a | b + a < a ==> True (if Type(a) = Int ∧ ltZeroIntInHyps b)
     - e < N + e ==> True (if N > 0 ∧ Type(N) ∈ [Nat, Int])
     - e < N + e ==> False (if N < 0 ∧ Type(N) = Int)
     - a < a + b | a < b + a ==> False (if Type(a) = Nat ∧ eqZeroNatInHyps b)
     - a < a + b | a < b + a ==> True (if Type(a) = Nat ∧ gtZeroNatInHyps b)
     - a < a + b | a < b + a ==> False (if Type(a) = Int ∧ leqZeroIntInHyps b)
     - a < a + b | a < b + a ==> True (if Type(a) = Int ∧ gtZeroIntInHyps b)
     - N1 + a < N2 ==> False (if Type(a) = Nat ∧ N2 ≤ N1)
     - N1 + a < N2 ==> a < N2 "-" N1 (if Type(a) = Nat ∧ N2 > N1)
     - N1 + a < N2 ==> a < N2 "-" N1 (if Type(a) = Int)
     - N1 < N2 + a ==> True (if Type(a) = Nat ∧ N1 < N2)
     - N1 < N2 + a ==> N1 "-" N2 < a (if Type(a) = Nat ∧ N1 ≥ N2)
     - N1 < N2 + a ==> N1 "-" N2 < a  (if Type(a) = Int)
     - N1 + a < N2 + b ==> N1 "-" min(N1, N2) + a < N2 "-" min(N1, N2) + b (if Type(a) ∈ [Nat, Int])
     - a < 1 + b ==> ¬ (b < a) (if Type(a) ∈ [Nat, Int])
     - 0 < x + y ==> True (if Type (x) ∈ Int ∧ geqZeroIntInHyps x ∧ gtZeroIntInHyps y)
     - 0 < x + y ==> True (if Type (x) ∈ Int ∧ gtZeroIntInHyps x ∧ geqZeroIntInHyps y)
     - 0 < x + y ==> False (if Type (x) = Int ∧ ltZeroIntInHyps x ∧ leqZeroIntInHyps y)
     - 0 < x + y ==> False (if Type (x) = Int ∧ leqZeroIntInHyps x ∧ ltZeroIntInHyps y)
     - 0 < x + y ==> True (if Type (x) = Nat ∧ (nonZeroNatInHyps x ∨ nonZeroNatInHyps y))
     - n.log2 < N ==> n < 2 ^ N (if Type (n) = Nat ∧ N ≠ 0)
     - n.log2 < n ==> 0 < n (if Type (n) = Nat)
     - n.log2 < k ==> n < 2 ^ k (if Type (n) = Nat ∧ (nonZeroNatInHyps n ∨ nonZeroNatInHyps k)
     - n < n.log2 ==> False (if Type (n) = Nat)
     - k < n.log2 ==> ¬ (n < 2 ^ (1 + k))
     - n < 2 ^ n.log2 ===> False (if Type (n) = Nat ∧ nonZeroNatInHyps n)
     - n < 2 ^ (N + n.log2) ===> True (if Type (n) = Nat ∧ N ≠ 0)
     - n < N ^ n ==> True (if Type(n) = Nat ∧ N ≠ 0)

   The simplifications are only applied when isOpaqueRelational predicate is satisfied
   NOTE: `LT.lt` is expected to be unfolded if isOpaqueRelational predicate is not satisfied.
   However, unfolding will not be performed for class constraint [LT α] that does not have a defined instance
   (see `getUnfoldFunDef?`).

   Assume that f = Expr.const ``LT.lt.
   Do nothing if operator is partially applied (i.e., args.size < 4)
-/
def optimizeLT (f : Expr) (args: Array Expr) : TranslateEnvT Expr := do
 let Expr.const n u := f | throwEnvError "optimizeLT: named expression expected !!!"
 if !(← isOpaqueRelational n u args) then return ← mkAppNExpr f args
 if args.size != 4 then return ← mkAppNExpr f args
 -- args[0] is sort parameter
 -- args[1] LT instance
 -- args[2] left operand
 -- args[3] right operand
 let op1 := args[2]!
 let op2 := args[3]!
 if (exprEq op1 op2) then return (← mkPropFalse)
 if (isZeroNat op2) then return (← mkPropFalse)
 if let some r ← intZeroLtNorm? op1 op2 then return r
 if let some r ← cstLTProp? op1 op2 then return r
 if ← predCstLTInHyp op1 op2 then return (← mkPropFalse)
 if let some r ← isIntNegLtReduce? op1 op2 then return r
 if (isOneNat op2) then setRestart; return (← mkNatEqExpr (← mkNatLitExpr 0) op1)
 if let some r ← intCtorLTReduce? op1 op2 then return r
 if let some r ← intRelLeftReduce? op1 op2 then return r
 if let some r ← intRelRightReduce? op1 op2 then return r
 if let some r ← natRelLeftReduce? op1 op2 then return r
 if let some r ← natRelRightReduce? op1 op2 then return r
 if let some r ← addNatLeftLtReduce? op1 op2 then return r
 if let some r ← addNatRightLtReduce? op1 op2 then return r
 if let some r ← addIntLeftLtReduce? op1 op2 then return r
 if let some r ← addIntRightLtReduce? op1 op2 then return r
 if let some r ← addNatBothReduce? op1 op2 then return r
 if let some r ← addIntBothReduce? op1 op2 then return r
 if let some r ← intLtNorm? op1 op2 then return r
 if let some r ← natLtNorm? op1 op2 then return r
 if let some r ← intZeroLtSum? op1 op2 then return r
 if let some r ← natZeroLtSumReduce? op1 op2 then return r
 if let some r ← natLogLtReduce? op1 op2 then return r
 if let some r ← natPowLogLtReduce? op1 op2 then return r
 if let some r ← natPowLtReduce? op1 op2 then return r
 mkAppNExpr f args

 where
   /- Given `op1` and `op2` corresponding to the operands for `LT.lt`,
       - When `op1 := Int.neg x` ∧ `op2 := Int.neg y`:
          - return `y < x`
      - When `op1 := Int.ofNat x` ∧ `op2 := Int.ofNat y`:
          - return `x < y`
      - Otherwise `none`.
   -/
   intCtorLTReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
     match op1, op2 with
     | Expr.app (Expr.const ``Int.neg _) e1, Expr.app (Expr.const ``Int.neg _) e2 =>
         setRestart
         mkApp2Expr (← mkIntLtOp) e2 e1
     | Expr.app (Expr.const ``Int.ofNat _) e1, Expr.app (Expr.const ``Int.ofNat _) e2 =>
          setRestart
          mkApp2Expr (← mkNatLtOp) e1 e2
     | _, _ => return none

   /-- Given `op1` and `op2` corresponding to the operands for `LT.lt` such that,
     `op1 := N1 + a`, `op2 := N2 + b` and Type(a) = Nat`:
       - return `some N1 "-" min(N1, N2) + a < N2 "-" min(N1, N2) + b`
      Otherwise `none`
   -/
   addNatBothReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
     let some (e1, e2) := natAdd? op1 | return none
     let some (e3, e4) := natAdd? op2 | return none
     let some n1 := isNatValue? e1 | return none
     let some n2 := isNatValue? e3 | return none
     let mkAdd (a : Nat) (b : Expr) := do
       if a == 0 then return b
       else mkApp2Expr (← mkNatAddOp) (← mkNatLitExpr a) b
     setRestart
     let minValue := min n1 n2
     let leftValue := n1 - minValue
     let rightValue := n2 - minValue
     let op1' ← mkAdd leftValue e2
     let op2' ← mkAdd rightValue e4
     mkApp4Expr f args[0]! args[1]! op1' op2'

   /-- Given `op1` and `op2` corresponding to the operands for `LT.lt` such that,
     `op1 := N1 + a`, `op2 := N2 + b` and Type(a) = Int`:
       - return `some N1 "-" min(N1, N2) + a < N2 "-" min(N1, N2) + b`
      Otherwise `none`
   -/
   addIntBothReduce? (op1 : Expr) (op2 : Expr) : TranslateEnvT (Option Expr) := do
     let some (e1, e2) := intAdd? op1 | return none
     let some (e3, e4) := intAdd? op2 | return none
     let some n1 := isIntValue? e1 | return none
     let some n2 := isIntValue? e3 | return none
     let mkAdd (a : Int) (b : Expr) := do
       if a == 0 then return b
       else mkApp2Expr (← mkIntAddOp) (← mkIntLitExpr a) b
     setRestart
     let minValue := min n1 n2
     let leftValue := n1 - minValue
     let rightValue := n2 - minValue
     let op1' ← mkAdd leftValue e2
     let op2' ← mkAdd rightValue e4
     mkApp4Expr f args[0]! args[1]! op1' op2'


/-- Apply the following snormalization rule on `LE.le` :
     - e1 ≤ e2 ==> ¬ (e2 < e1)

   This normalization rule is applied only when isOpaqueRelational predicate is satisfied

   NOTE: `LE.le` is expected to be unfolded if isOpaqueRelational predicate is not satisfied.
   However, unfolding will not be performed for class constraint [LE α] that does not have a defined instance
   (see `getUnfoldFunDef?`).

   Assume that f = Expr.const ``LE.le.
-/
def optimizeLE (f : Expr) (args: Array Expr) : TranslateEnvT Expr := do
 let Expr.const n u := f | throwEnvError "optimizeLE: named expression expected !!!"
 if !(← isOpaqueRelational n u args) then return ← mkAppNExpr f args
 if args.size == 4 then
   -- args[0] is sort parameter
   -- args[1] Le instance
   -- args[2] left operand
   -- args[3] right operand
   let le_type := args[0]!
   let op1 := args[2]!
   let op2 := args[3]!
   setRestart
   mkNotLtExpr le_type op2 op1
 else if args.size == 2 then
   -- we need to return a lambda term here, i.e.,
   -- λ e1 e2 => ¬ (e2 < e1)
   let le_type := args[0]!
   let body ← mkNotLtExpr le_type (← mkBVarExpr 0) (← mkBVarExpr 1)
   let lam1 ← mkLambdaExpr `y BinderInfo.default le_type body
   mkLambdaExpr `x BinderInfo.default le_type lam1
 else throwEnvError "optimizeLE: at least 2 arguments expected but got {reprStr args}"

 where
   mkNotLtExpr (t : Expr) (op1 : Expr) (op2 : Expr) : TranslateEnvT Expr := do
     let ltInst ← findLtInstance t
     let ltExpr ← mkApp4Expr (← mkLtOp) t ltInst op1 op2
     mkAppExpr (← mkPropNotOp) ltExpr

   findLtInstance (t : Expr) : TranslateEnvT Expr := do
     let some ltInst ← trySynthConstraintInstance? (← mkAppExpr (← mkLTConst) t)
       | throwEnvError "optimizeLE: synthesize instance for [LT {reprStr t} cannot be found"
     return ltInst

/-- Apply simplification and normalization rules on `LE.le` and `LT.lt` :
-/
def optimizeRelational? (f : Expr) (args: Array Expr) : TranslateEnvT (Option Expr) := do
 let Expr.const n _ := f | return none
 match n with
  | ``LE.le => optimizeLE f args
  | ``LT.lt => optimizeLT f args
  | _ => return none


end Blaster.Optimize
