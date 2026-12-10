import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Tests.OptimizeOr
/-! ## Test objectives to validate normalization and simplification rules on ``Or -/

/-! Test cases for simplification rule `False ∨ e ==> e`. -/

-- False ∨ True ===> True
#testOptimize [ "OrFalse_1" ] False ∨ True ===> True

-- (False ∨ True) = True ===> True
#testOptimize [ "OrFalse_2" ] (False ∨ True) = True ===> True

-- True ∨ False ===> True
#testOptimize [ "OrFalse_3" ] True ∨ False ===> True

-- False ∨ False ===> False
#testOptimize [ "OrFalse_4" ] False ∨ False ===> False

-- a ∨ False ===> a
#testOptimize [ "OrFalse_5" ] ∀ (a : Prop), a ∨ False ===> ∀ (a : Prop), a

-- (a ∨ False) = a ===> True
#testOptimize [ "OrFalse_6" ] ∀ (a : Prop), (a ∨ False) = a ===> True

-- False ∨ a ===> a
#testOptimize [ "OrFalse_7" ] ∀ (a : Prop), False ∨ a ===> ∀ (a : Prop), a

-- False ∨ (a ∧ b) ===> a ∧ b
#testOptimize [ "OrFalse_8" ] ∀ (a b : Prop), False ∨ (a ∧ b) ===> ∀ (a b : Prop), a ∧ b

-- (a ∨ b) ∨ False ===> a ∨ b
#testOptimize [ "OrFalse_9" ] ∀ (a b : Prop), (a ∨ b) ∨ False ===> ∀ (a b : Prop), a ∨ b

-- (a ∨ False) ∨ b  ===> a ∨ b
#testOptimize [ "OrFalse_10" ] ∀ (a b : Prop), (a ∨ False) ∨ b ===> ∀ (a b : Prop), a ∨ b

-- (False ∨ a) ∨ b  ===> a ∨ b
#testOptimize [ "OrFalse_11" ] ∀ (a b : Prop), (False ∨ a) ∨ b ===> ∀ (a b : Prop), a ∨ b

-- (a ∧ False) ∨ (a ∨ b) ===> a ∨ b
#testOptimize [ "OrFalse_12" ] ∀ (a b : Prop), (a ∧ False) ∨ (a ∨ b) ===>
                               ∀ (a b : Prop), a ∨ b

-- (a ∧ False) ∨ (b ∨ ¬ b) ===> True
#testOptimize [ "OrFalse_13"] ∀ (a b : Prop), (a ∧ False) ∨ (b ∨ ¬ b) ===> True

-- (a ∧ ¬ a) ∨ (b ∧ ¬ b) ===> False
#testOptimize [ "OrFalse_14"] ∀ (a b : Prop), (a ∧ ¬ a) ∨ (b ∧ ¬ b) ===> False

-- ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ ¬a) ∨ ((b ∧ a) ∧ ¬(a ∧ b)) ===> False
#testOptimize [ "OrFalse_15"] ∀ (a b c : Prop), ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ ¬a) ∨ ((b ∧ a) ∧ ¬(a ∧ b)) ===> False

/-! Test cases for simplification rule `True ∨ e ==> True`. -/

-- True ∨ True ===> True
#testOptimize [ "OrTrue_1" ] True ∨ True ===> True

-- (True ∨ True) = True ===> True
#testOptimize [ "OrTrue_2" ] (True ∨ True) = True ===> True

-- a ∨ True ===> True
#testOptimize [ "OrTrue_3" ] ∀ (a : Prop), a ∨ True ===> True

-- (a ∨ True) = True ===> True
#testOptimize [ "OrTrue_4" ] ∀ (a : Prop), (a ∨ True) = True ===> True

-- True ∨ a ===> True
#testOptimize [ "OrTrue_5" ] ∀ (a : Prop), True ∨ a ===> True

-- True ∨ (a ∧ b) ===> True
#testOptimize [ "OrTrue_6" ] ∀ (a b : Prop), True ∨ (a ∧ b) ===> True

-- (a ∨ b) ∨ True ===> True
#testOptimize [ "OrTrue_7" ] ∀ (a b : Prop), (a ∨ b) ∨ True ===> True

-- (a ∨ True) ∨ b  ===> True
#testOptimize [ "OrTrue_8" ] ∀ (a b : Prop), (a ∨ True) ∨ b ===> True

-- (True ∨ a) ∨ b ===> True
#testOptimize [ "OrTrue_9" ] ∀ (a b : Prop), (True ∨ a) ∨ b ===> True

-- (a ∨ True) ∨ (a ∨ b) ===> True
#testOptimize [ "OrTrue_10" ] ∀ (a b : Prop), (a ∨ True) ∨ (a ∨ b) ===> True

-- (a ∧ b) ∨ (b ∨ ¬ b) ===> True
#testOptimize [ "OrTrue_11"] ∀ (a b : Prop), (a ∧ b) ∨ (b ∨ ¬ b) ===> True

-- (a ∨ ¬ a) ∨ (b ∧ ¬ b) ===> True
#testOptimize [ "OrTrue_12"] ∀ (a b : Prop), (a ∨ ¬ a) ∨ (b ∧ ¬ b) ===> True

-- ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ ¬a) ∨ ((b ∧ a) ∧ c)) ===> True
#testOptimize [ "OrTrue_13"] ∀ (a b c : Prop), ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ ¬a) ∨ ((b ∧ a) ∧ c) ===> True


/-! Test cases for simplification rule `e ∨ ¬ e ==> True`. -/

-- a ∨ ¬ a ===> True
#testOptimize [ "OrNeg_1" ] ∀ (a : Prop), a ∨ ¬ a ===> True

-- (a ∨ ¬ a) = True ===> True
#testOptimize [ "OrNeg_2" ] ∀ (a : Prop), (a ∨ ¬ a) = True ===> True

-- (a ∧ b) ∨ ¬ (b ∧ a) ===> True
#testOptimize [ "OrNeg_3" ] ∀ (a b : Prop), (a ∧ b) ∨ ¬ (b ∧ a) ===> True

-- (a ∨ b) ∨ ¬ (b ∨ a) ===> True
#testOptimize [ "OrNeg_4" ] ∀ (a b : Prop), (a ∨ b) ∨ ¬ (b ∨ a) ===> True

-- ¬ a ∨ a ===> True
#testOptimize [ "OrNeg_5" ] ∀ (a : Prop), ¬ a ∨ a ===> True

-- (¬ a ∨ a) = True ===> True
#testOptimize [ "OrNeg_6" ] ∀ (a : Prop), (¬ a ∨ a) = True ===> True

-- ¬ (a ∧ b) ∨ (b ∧ a) ===> True
#testOptimize [ "OrNeg_7" ] ∀ (a b : Prop), ¬ (a ∧ b) ∨ (b ∧ a) ===> True

-- ¬ (a ∨ b) ∨ (b ∨ a) ===> True
#testOptimize [ "OrNeg_8" ] ∀ (a b : Prop), ¬ (a ∨ b) ∨ (b ∨ a) ===> True

-- ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ ¬a) ===> True
#testOptimize [ "OrNeg_9"] ∀ (a b c : Prop), (a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ ¬a ===> True

-- ((¬ a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ a) ===> True
#testOptimize [ "OrNeg_10"] ∀ (a b c : Prop), (¬ a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ a ===> True


/-! Test cases to ensure that simplification rule `e ∨ ¬ e ==> True` is not applied wrongly. -/

-- ¬ a ∨ b ===> ¬ a ∨ b
-- NOTE: reordering applied on operands
#testOptimize [ "OrNegUnchanged_1" ] ∀ (a b : Prop), ¬ a ∨ b ===> ∀ (a b : Prop), b ∨ ¬ a

-- b ∨ ¬ a ===> b ∨ ¬ a
#testOptimize [ "OrNegUnchanged_2" ] ∀ (a b : Prop), b ∨ ¬ a ===> ∀ (a b : Prop), b ∨ ¬ a

-- ¬ (a ∧ b) ∨ c ===> ¬ (a ∧ b) ∨ c
-- NOTE: reordering applied on operands
#testOptimize [ "OrNegUnchanged_3" ] ∀ (a b c : Prop), ¬ (a ∧ b) ∨ c ===>
                                     ∀ (a b c : Prop), c ∨ ¬ (a ∧ b)

-- c ∨ ¬ (a ∨ b) ===> c ∨ ¬ (a ∨ b)
#testOptimize [ "OrNegUnchanged_4" ] ∀ (a b c : Prop), c ∨ ¬ (a ∨ b) ===>
                                     ∀ (a b c : Prop), c ∨ ¬ (a ∨ b)

-- (a ∧ b) ∨ ¬ (c ∧ d) ===> (a ∧ b) ∨ ¬ (c ∧ d)
-- NOTE: reordering applied on operands
#testOptimize [ "OrNegUnchanged_5" ] ∀ (a b c d : Prop), (a ∧ b) ∨ ¬ (c ∧ d) ===>
                                     ∀ (a b c d : Prop), ¬ (c ∧ d) ∨ (a ∧ b)

-- ¬ a ∨ ¬ a ===> ¬
#testOptimize [ "OrNegUnchanged_6" ] ∀ (a : Prop), ¬ a ∨ ¬ a ===> ∀ (a : Prop), ¬ a

-- ¬ a ∨ ¬ b ==> ¬ a ∨ ¬ b
#testOptimize [ "OrNegUnchanged_7" ] ∀ (a b : Prop), (¬ a) ∨ ¬ b ===>
                                     ∀ (a b : Prop), (¬ a) ∨ ¬ b



/-! Test cases for simplification rule `true = e ∨ false = e ==> True`. -/

-- ∀ (a : Bool), true = a ∨ false = a ===> True
#testOptimize [ "OrNegBoolEq_1" ] ∀ (a : Bool), true = a ∨ false = a ===> True

-- ∀ (a : Bool), true = a ∨ a = false ===> True
#testOptimize [ "OrNegBoolEq_2" ] ∀ (a : Bool), true = a ∨ a = false ===> True

-- ∀ (a : Bool), a = true ∨ a = false ===> True
#testOptimize [ "OrNegBoolEq_3" ] ∀ (a : Bool), a = true ∨ a = false ===> True

-- ∀ (a : Bool), a = false ∨ a = true ===> True
#testOptimize [ "OrNegBoolEq_4" ] ∀ (a : Bool), a = false ∨ a = true ===> True

-- ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∨ c = true ===> True
#testOptimize [ "OrNegBoolEq_5" ]
  ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∨ c = true ===> True

-- ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∨ c = true ===> True
#testOptimize [ "OrNegBoolEq_6" ]
  ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∨ c = (b || !b) ===> True



/-! Test cases to ensure that simplification rule `true = e ∨ false = e ==> True`
    is not wrongly applied.
-/

-- ∀ (a b : Bool), true = a ∨ false = b ===> ∀ (a b : Bool), true = (a || !b)
#testOptimize [ "OrNegBoolEqUnchanged_1" ]
  ∀ (a b : Bool), true = a ∨ false = b ===> ∀ (a b : Bool), true = (a || !b)

-- ∀ (a b : Bool), true = a ∨ b = false ===> ∀ (a b : Bool), true = (a || !b)
#testOptimize [ "OrNegBoolEqUnchanged_2" ]
  ∀ (a b : Bool), true = a ∨ b = false ===> ∀ (a b : Bool), true = (a || !b)

-- ∀ (a b c : Bool), c = ((a && b) && (b && a)) ∨ c = true ===>
-- ∀ (a b c : Bool), c = (a && b) ∨ true = c
#testOptimize [ "OrNegBoolEqUnchanged_3" ]
  ∀ (a b c : Bool), c = ((a && b) && (b && a)) ∨ c = true ===>
  ∀ (a b c : Bool), c = (a && b) ∨ true = c



/-! Test cases for simplification rule `e1 ∨ e2 ==> e1 (if e1 =ₚₜᵣ e2)`. -/

-- a ∨ a ===> a
#testOptimize [ "OrSubsumption_1" ] ∀ (a : Prop), a ∨ a ===> ∀ (a : Prop), a

-- (a ∨ a) = a ===> True
#testOptimize [ "OrSubsumption_2" ] ∀ (a : Prop), (a ∨ a) = a ===> True


-- (a ∧ b) ∨ (b ∧ a) ===> a ∧ b
#testOptimize [ "OrSubsumption_3" ] ∀ (a b : Prop), (a ∧ b) ∨ (b ∧ a) ===> ∀ (a b : Prop), a ∧ b

-- ((b ∨ b) ∧ a) ∨ (a ∧ b) ===> a ∧ b
#testOptimize [ "OrSubsumption_4" ] ∀ (a b : Prop), ((b ∨ b) ∧ a) ∨ (a ∧ b) ===> ∀ (a b : Prop), a ∧ b

-- ((b ∨ b) ∧ a) ∨ ((a ∧ a) ∧ b) ===> a ∧ b
#testOptimize [ "OrSubsumption_5" ] ∀ (a b : Prop), ((b ∨ b) ∧ a) ∨ ((a ∧ a) ∧ b) ===> ∀ (a b : Prop), a ∧ b


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
     - `False ∨ e ==> e`
     - `True ∨ e ==> True`
     - `e1 ∨ e2 ==> e1 (if e1 =ₚₜᵣ e2)`
-/

-- a ∨ b ===> a ∨ b
#testOptimize [ "OrUnchanged_1" ] ∀ (a b : Prop), a ∨ b ===> ∀ (a b : Prop), a ∨  b

-- (a ∧ c) ∨ (b ∨ d) ===> (a ∧ c) ∨ (b ∨ d)
#testOptimize [ "OrUnchanged_2" ] ∀ (a b c d : Prop), (a ∧ c) ∨ (b ∨ d) ===>
                                  ∀ (a b c d : Prop), (a ∧ c) ∨ (b ∨ d)


/-! Test cases for normalization rule `e1 ∨ e2 ==> e2 ∨ e1 (if e2 <ₒ e1)`. -/

-- a ∨ b = a ∨ b ===> True
#testOptimize [ "OrCommut_1" ] ∀ (a b : Prop), (a ∨ b) = (a ∨ b) ===> True

-- a ∨ b = b ∨ a ===> True
#testOptimize [ "OrCommut_2" ] ∀ (a b : Prop), (a ∨ b) = (b ∨ a) ===> True

-- b ∨ a ===> a ∨ b (when `a` declared first)
#testOptimize [ "OrCommut_3" ] ∀ (a b : Prop), b ∨ a ===> ∀ (a b : Prop), a ∨ b

-- (a ∨ (b ∨ c)) = ((c ∨ b) ∨ a) ===> True
#testOptimize [ "OrCommut_4" ] ∀ (a b c : Prop), (a ∨ (b ∨ c)) = ((c ∨ b) ∨ a) ===> True


/-! Test cases for simplification rule `e1 ∨ e2 ==> True (if isNotRelNumOf e1 e2 ∨ isNotRelNumOf e2 e1)`,
    i.e., `N < a ∨ a < "N + 1" ==> True` (with Type(a) ∈ [Nat, Int]): the two literal bounds are
    complementary (`a < "N + 1"` is the normal form of `¬ (N < a)`). On `Nat`, `a < 1` is normalized
    to `0 = a`, hence the case `N = 0` is `0 < a ∨ 0 = a ==> True`. -/

-- 5 < a ∨ a < 6 ===> True (with Type(a) = Nat)
#testOptimize [ "OrNotRelNum_1" ] ∀ (a : Nat), 5 < a ∨ a < 6 ===> True

-- a < 6 ∨ 5 < a ===> True (with Type(a) = Nat)
#testOptimize [ "OrNotRelNum_2" ] ∀ (a : Nat), a < 6 ∨ 5 < a ===> True

-- (5 < a ∨ a < 6) = True ===> True (with Type(a) = Nat)
#testOptimize [ "OrNotRelNum_3" ] ∀ (a : Nat), (5 < a ∨ a < 6) = True ===> True

-- 5 < a + b ∨ a + b < 6 ===> True (with Type(a) = Nat)
#testOptimize [ "OrNotRelNum_4" ] ∀ (a b : Nat), 5 < a + b ∨ a + b < 6 ===> True

-- 5 < a ∨ a < 6 ===> True (with Type(a) = Int)
#testOptimize [ "OrNotRelNum_5" ] ∀ (a : Int), 5 < a ∨ a < 6 ===> True

-- a < 6 ∨ 5 < a ===> True (with Type(a) = Int)
#testOptimize [ "OrNotRelNum_6" ] ∀ (a : Int), a < 6 ∨ 5 < a ===> True

-- -1 < a ∨ a < 0 ===> True (with Type(a) = Int)
#testOptimize [ "OrNotRelNum_7" ] ∀ (a : Int), -1 < a ∨ a < 0 ===> True

-- -6 < a ∨ a < -5 ===> True (with Type(a) = Int)
#testOptimize [ "OrNotRelNum_8" ] ∀ (a : Int), -6 < a ∨ a < -5 ===> True

-- 5 < a ∨ a ≤ 5 ===> True (with Type(a) = Nat)
-- NOTE: `a ≤ 5` is normalized to `a < 6` beforehand
#testOptimize [ "OrNotRelNum_9" ] ∀ (a : Nat), 5 < a ∨ a ≤ 5 ===> True

-- 5 ≤ a ∨ a < 5 ===> True (with Type(a) = Int)
-- NOTE: `5 ≤ a` is normalized to `4 < a` beforehand
#testOptimize [ "OrNotRelNum_10" ] ∀ (a : Int), 5 ≤ a ∨ a < 5 ===> True

-- 5 < 2 + a ∨ 2 + a < 6 ===> True (with Type(a) = Nat)
-- NOTE: the operands are normalized to `3 < a` and `a < 4` beforehand
#testOptimize [ "OrNotRelNum_11" ] ∀ (a : Nat), 5 < 2 + a ∨ 2 + a < 6 ===> True

-- (5 < a ∨ a < 6) ∨ c ===> True
#testOptimize [ "OrNotRelNum_12" ] ∀ (a : Nat) (c : Prop), (5 < a ∨ a < 6) ∨ c ===> True

-- c ∨ (a < 6 ∨ 5 < a) ===> True
#testOptimize [ "OrNotRelNum_13" ] ∀ (a : Nat) (c : Prop), c ∨ (a < 6 ∨ 5 < a) ===> True

-- (5 < a ∨ a < 6) ∧ c ===> c
#testOptimize [ "OrNotRelNum_14" ] ∀ (a : Nat) (c : Prop), (5 < a ∨ a < 6) ∧ c ===> ∀ (c : Prop), c

-- 0 < a ∨ a < 1 ===> True (with Type(a) = Nat)
-- NOTE: `a < 1` is normalized to `0 = a` beforehand
#testOptimize [ "OrNotRelNum_15" ] ∀ (a : Nat), 0 < a ∨ a < 1 ===> True

-- 0 = a ∨ 0 < a ===> True (with Type(a) = Nat)
#testOptimize [ "OrNotRelNum_16" ] ∀ (a : Nat), 0 = a ∨ 0 < a ===> True

-- 0 < a ∨ a = 0 ===> True (with Type(a) = Nat)
#testOptimize [ "OrNotRelNum_17" ] ∀ (a : Nat), 0 < a ∨ a = 0 ===> True

-- 0 < a + b ∨ 0 = a + b ===> True (with Type(a) = Nat)
#testOptimize [ "OrNotRelNum_18" ] ∀ (a b : Nat), 0 < a + b ∨ 0 = a + b ===> True


/-! Test cases for simplification rule `e1 ∨ e2 ==> r (if some r ← isEqRelNum? e1 e2)` (and symmetric),
    i.e., `a < b ∨ ¬ (a = b)` (with Type(a) ∈ [Nat, Int]): since `a < b` entails `¬ (a = b)`, the
    disjunction is equivalent to `¬ (a = b)`. -/

-- a < b ∨ ¬ (a = b) ===> ¬ (a = b) (with Type(a) = Nat)
#testOptimize [ "OrEqRelNum_1" ] ∀ (a b : Nat), a < b ∨ ¬ (a = b) ===> ∀ (a b : Nat), ¬ (a = b)

-- a < b ∨ ¬ (b = a) ===> ¬ (a = b) (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "OrEqRelNum_2" ] ∀ (a b : Nat), a < b ∨ ¬ (b = a) ===> ∀ (a b : Nat), ¬ (a = b)

-- ¬ (a = b) ∨ a < b ===> ¬ (a = b) (with Type(a) = Nat)
#testOptimize [ "OrEqRelNum_3" ] ∀ (a b : Nat), ¬ (a = b) ∨ a < b ===> ∀ (a b : Nat), ¬ (a = b)

-- a < b ∨ a ≠ b ===> ¬ (a = b) (with Type(a) = Int)
#testOptimize [ "OrEqRelNum_4" ] ∀ (a b : Int), a < b ∨ a ≠ b ===> ∀ (a b : Int), ¬ (a = b)

-- b ≠ a ∨ a < b ===> ¬ (a = b) (with Type(a) = Int)
#testOptimize [ "OrEqRelNum_5" ] ∀ (a b : Int), b ≠ a ∨ a < b ===> ∀ (a b : Int), ¬ (a = b)

-- (a < b ∨ ¬ (a = b)) = ¬ (a = b) ===> True (with Type(a) = Nat)
#testOptimize [ "OrEqRelNum_6" ] ∀ (a b : Nat), (a < b ∨ ¬ (a = b)) = ¬ (a = b) ===> True

-- ¬ (a = b) → a < b ∨ ¬ (a = b) ===> True (with Type(a) = Nat)
#testOptimize [ "OrEqRelNum_7" ] ∀ (a b : Nat), ¬ (a = b) → a < b ∨ ¬ (a = b) ===> True

-- b < a → a < b ∨ ¬ (a = b) ===> True (with Type(a) = Nat)
-- NOTE: `¬ (a = b)` is derived from the hypothesis `b < a`
#testOptimize [ "OrEqRelNum_8" ] ∀ (a b : Nat), b < a → a < b ∨ ¬ (a = b) ===> True


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
     - `N < a ∨ a < "N + 1" ==> True` (with Type(a) ∈ [Nat, Int])
     - `a < b ∨ ¬ (a = b) ==> ¬ (a = b)` (with Type(a) ∈ [Nat, Int])
-/

-- 5 < a ∨ a < 7 ===> a < 7 ∨ 5 < a (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "OrRelNumUnchanged_1" ] (norm-result: 1)
  ∀ (a : Nat), 5 < a ∨ a < 7 ===> ∀ (a : Nat), a < 7 ∨ 5 < a

-- 6 < a ∨ a < 5 ===> a < 5 ∨ 6 < a (with Type(a) = Nat)
-- NOTE: the bounds are not complementary (both propositions are false for `a = 5` and `a = 6`)
#testOptimize [ "OrRelNumUnchanged_2" ] (norm-result: 1)
  ∀ (a : Nat), 6 < a ∨ a < 5 ===> ∀ (a : Nat), a < 5 ∨ 6 < a

-- 5 < a ∨ b < 6 ===> b < 6 ∨ 5 < a (with Type(a) = Type(b) = Nat)
#testOptimize [ "OrRelNumUnchanged_3" ] (norm-result: 1)
  ∀ (a b : Nat), 5 < a ∨ b < 6 ===> ∀ (a b : Nat), b < 6 ∨ 5 < a

-- 6 < a ∨ a < 5 ===> a < 5 ∨ 6 < a (with Type(a) = Int)
#testOptimize [ "OrRelNumUnchanged_4" ] (norm-result: 1)
  ∀ (a : Int), 6 < a ∨ a < 5 ===> ∀ (a : Int), a < Int.ofNat 5 ∨ Int.ofNat 6 < a

-- a < b ∨ b < a + 1 ===> True (with Type(a) = Nat)
-- NOTE: the rule requires literal bounds; here `b < 1 + a` is normalized to `¬ (a < b)` beforehand
--       (see rule `a < 1 + b ==> ¬ (b < a)`) and `e ∨ ¬ e ==> True` applies instead
#testOptimize [ "OrRelNumUnchanged_5" ] ∀ (a b : Nat), a < b ∨ b < a + 1 ===> True

-- 0 < a ∨ 1 = a ===> 1 = a ∨ 0 < a (with Type(a) = Nat)
-- NOTE: the `N = 0` case requires the equality `0 = a`
#testOptimize [ "OrRelNumUnchanged_10" ] (norm-result: 1) ∀ (a : Nat), 0 < a ∨ 1 = a ===> ∀ (a : Nat), 1 = a ∨ 0 < a

-- 0 < a ∨ 0 = a ===> 0 = a ∨ 0 < a (with Type(a) = Int)
-- NOTE: the `N = 0` case only applies to `Nat`
#testOptimize [ "OrRelNumUnchanged_11" ] (norm-result: 1)
  ∀ (a : Int), 0 < a ∨ 0 = a ===> ∀ (a : Int), Int.ofNat 0 = a ∨ Int.ofNat 0 < a

-- a < b ∨ ¬ (a = c) ===> a < b ∨ ¬ (a = c) (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "OrRelNumUnchanged_6" ] ∀ (a b c : Nat), a < b ∨ ¬ (a = c) ===> ∀ (a b c : Nat), ¬ (a = c) ∨ a < b

-- a < b ∨ ¬ (b < a) ===> a < b ∨ ¬ (b < a) (with Type(a) = Nat)
#testOptimize [ "OrRelNumUnchanged_7" ] ∀ (a b : Nat), a < b ∨ ¬ (b < a) ===> ∀ (a b : Nat), ¬ (b < a) ∨ a < b

-- x < y ∨ ¬ (x = y) ===> x < y ∨ ¬ (x = y) (with Type(x) = Type(y) = α)
#testOptimize [ "OrRelNumUnchanged_8" ]
  ∀ (α : Type) [LT α] (x y : α), x < y ∨ ¬ (x = y) ===> ∀ (α : Type) [LT α] (x y : α), ¬ (x = y) ∨ x < y

-- s < t ∨ ¬ (s = t) ===> s < t ∨ ¬ (s = t) (with Type(s) = Type(t) = String)
#testOptimize [ "OrRelNumUnchanged_9" ] ∀ (s t : String), s < t ∨ ¬ (s = t) ===> ∀ (s t : String), ¬ (s = t) ∨ s < t


end Tests.OptimizeOr
