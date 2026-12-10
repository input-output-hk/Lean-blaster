import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Test.OptimizeAnd
/-! ## Test objectives to validate normalization and simplification rules on ``And -/

/-! Test cases for simplification rule `False ∧ e ==> False`. -/

-- False ∧ True ===> False
#testOptimize [ "AndFalse_1" ] False ∧ True ===> False

-- (False ∧ True) = False ===> True
#testOptimize [ "AndFalse_2" ] (False ∧ True) = False ===> True

-- True ∧ False ===> False
#testOptimize [ "AndFalse_3" ] True ∧ False ===> False

-- False ∧ False ===> False
#testOptimize [ "AndFalse_4" ] False ∧ False ===> False

-- a ∧ False ===> False
#testOptimize [ "AndFalse_5" ] ∀ (a : Prop), a ∧ False ===> False

-- (a ∧ False) = False ===> True
#testOptimize [ "AndFalse_6" ] ∀ (a : Prop), (a ∧ False) = False ===> True

-- False ∧ a ===> False
#testOptimize [ "AndFalse_7" ] ∀ (a : Prop), False ∧ a ===> False

-- False ∧ (a ∧ b) ===> False
#testOptimize [ "AndFalse_8" ] ∀ (a b : Prop), False ∧ (a ∧ b) ===> False

-- (a ∨ b) ∧ False ===> False
#testOptimize [ "AndFalse_9" ] ∀ (a b : Prop), (a ∨ b) ∧ False ===> False

-- (a ∧ False) ∧ b  ===> False
#testOptimize [ "AndFalse_10" ] ∀ (a b : Prop), (a ∧ False) ∧ b ===> False

-- (False ∧ a) ∧ b  ===> False
#testOptimize [ "AndFalse_11" ] ∀ (a b : Prop), (False ∧ a) ∧ b ===> False

-- (a ∧ False) ∧ (a ∧ b) ===> False
#testOptimize [ "AndFalse_12" ] ∀ (a b : Prop), (a ∧ False) ∧ (a ∧ b) ===> False

-- (a ∧ False) ∨ (b ∨ ¬ b) ===> True
#testOptimize [ "AndFalse_13"] ∀ (a b : Prop), (a ∧ False) ∨ (b ∨ ¬ b) ===> True

-- (a ∨ ¬ a) ∧ (b ∧ ¬ b) ===> False
#testOptimize [ "AndFalse_14"] ∀ (a b : Prop), (a ∨ ¬ a) ∧ (b ∧ ¬ b) ===> False

-- ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ ¬a) ∧ ((b ∧ a) ∧ ¬(a ∧ b)) ===> False
#testOptimize [ "AndFalse_15"] ∀ (a b c : Prop), ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ ¬a) ∧ ((b ∧ a) ∧ ¬(a ∧ b)) ===> False

-- let x := a ∨ a
-- let y := a ∧ ¬ x
-- ((y ∧ a) ∧ b) ===> False
#testOptimize [ "AndFalse_16" ] ∀ (a b : Prop), let x := a ∨ a; let y := a ∧ ¬ x; ((y ∧ a) ∧ b) ===> False


/-! Test cases for simplification rule `True ∧ e ==> e`. -/

-- True ∧ True ===> True
#testOptimize [ "AndTrue_1" ] True ∧ True ===> True

-- (True ∧ True) = True ===> True
#testOptimize [ "AndTrue_2" ] (True ∧ True) = True ===> True

-- a ∧ True ===> a
#testOptimize [ "AndTrue_3" ] ∀ (a : Prop), a ∧ True ===> ∀ (a : Prop), a

-- (a ∧ True) = a ===> True
#testOptimize [ "AndTrue_4" ] ∀ (a : Prop), (a ∧ True) = a ===> True

-- True ∧ a ===> a
#testOptimize [ "AndTrue_5" ] ∀ (a : Prop), True ∧ a ===> ∀ (a : Prop), a

-- True ∧ (a ∨ b) ===> a ∨ b
#testOptimize [ "AndTrue_6" ] ∀ (a b : Prop), True ∧ (a ∨ b) ===> ∀ (a b : Prop), a ∨ b

-- (a ∧ b) ∧ True ==> a ∧ b
#testOptimize [ "AndTrue_7" ] ∀ (a b : Prop), (a ∧ b) ∧ True ===> ∀ (a b : Prop), a ∧ b

-- (a ∧ True) ∧ b  ===> a ∧ b
#testOptimize [ "AndTrue_8" ] ∀ (a b : Prop), (a ∧ True) ∧ b ===> ∀ (a b : Prop), a ∧ b

-- (True ∧ a) ∧ b ===> a ∧ b
#testOptimize [ "AndTrue_9" ] ∀ (a b : Prop), (True ∧ a) ∧ b ===> ∀ (a b : Prop), a ∧ b

-- (a ∨ True) ∧ (a ∨ b) ===> a ∨ b
#testOptimize [ "AndTrue_10" ] ∀ (a b : Prop), (a ∨ True) ∧ (a ∨ b) ===> ∀ (a b : Prop), a ∨ b

-- (a ∧ b) ∧ (b ∨ ¬ b) ===> a ∧ b
#testOptimize [ "AndTrue_11"] ∀ (a b : Prop), (a ∧ b) ∧ (b ∨ ¬ b) ===> ∀ (a b : Prop), a ∧ b

-- (a ∨ ¬ a) ∧ (b ∨ ¬ b) ===> True
#testOptimize [ "AndTrue_12"] ∀ (a b : Prop), (a ∨ ¬ a) ∧ (b ∨ ¬ b) ===> True

-- ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ ¬a) ∧ ((b ∧ a) ∧ c)) ===> ((b ∧ a) ∧ c)
-- NOTE: reordering applied on operands
#testOptimize [ "AndTrue_13"] ∀ (a b c : Prop), ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∨ ¬a) ∧ ((b ∧ a) ∧ c) ===>
                              ∀ (a b c : Prop), c ∧ (a ∧ b)

-- let x := a ∧ a
-- let y := a ∨ ¬ x
-- ((y ∧ a) ∧ b) ===> (a ∧ b)
#testOptimize [ "AndTrue_14" ] ∀ (a b : Prop), let x := a ∧ a; let y := a ∨ ¬x; ((y ∧ a) ∧ b) ===>
                               ∀ (a b : Prop), a ∧ b


/-! Test cases for simplification rule `e ∧ ¬ e ==> False`. -/

-- a ∧ ¬ a ===> False
#testOptimize [ "AndNeg_1" ] ∀ (a : Prop), a ∧ ¬ a ===> False

-- (a ∧ ¬ a) = False ===> True
#testOptimize [ "AndNeg_2" ] ∀ (a : Prop), (a ∧ ¬ a) = False ===> True

-- (a ∧ b) ∧ ¬ (b ∧ a) ===> False
#testOptimize [ "AndNeg_3" ] ∀ (a b : Prop), (a ∧ b) ∧ ¬ (b ∧ a) ===> False

-- (a ∨ b) ∧ ¬ (b ∨ a) ===> False
#testOptimize [ "AndNeg_4" ] ∀ (a b : Prop), (a ∨ b) ∧ ¬ (b ∨ a) ===> False

-- ¬ a ∧ a ===> False
#testOptimize [ "AndNeg_5" ] ∀ (a : Prop), ¬ a ∧ a ===> False

-- (¬ a ∧ a) = False ===> True
#testOptimize [ "AndNeg_6" ] ∀ (a : Prop), (¬ a ∧ a) = False ===> True

-- ¬ (a ∧ b) ∧ (b ∧ a) ===> False
#testOptimize [ "AndNeg_7" ] ∀ (a b : Prop), ¬ (a ∧ b) ∧ (b ∧ a) ===> False

-- ¬ (a ∨ b) ∧ (b ∨ a) ===> True
#testOptimize [ "AndNeg_8" ] ∀ (a b : Prop), ¬ (a ∨ b) ∧ (b ∨ a) ===> False

-- ((a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ ¬ a) ===> False
#testOptimize [ "AndNeg_9"] ∀ (a b c : Prop), (a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ ¬ a ===> False

-- ((¬ a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ a) ===> False
#testOptimize [ "AndNeg_10"] ∀ (a b c : Prop), (¬ a ∨ ((b ∨ c) ∧ ¬(c ∨ b))) ∧ a ===> False


/-! Test cases to ensure that simplification rule `e ∧ ¬ e ==> False` is not applied wrongly. -/

-- ¬ a ∧ b ===> ¬ a ∧ b
-- NOTE: reordering applied on operands
#testOptimize [ "AndNegUnchanged_1" ] ∀ (a b : Prop), ¬ a ∧ b ===> ∀ (a b : Prop), b ∧ ¬ a

-- b ∧ ¬ a ===> b ∧ ¬ a
#testOptimize [ "AndNegUnchanged_2" ] ∀ (a b : Prop), b ∧ ¬ a ===> ∀ (a b : Prop), b ∧ ¬ a

-- ¬ (a ∧ b) ∧ c ===> ¬ (a ∧ b) ∧ c
-- NOTE: reordering applied on operands
#testOptimize [ "AndNegUnchanged_3" ] ∀ (a b c : Prop), ¬ (a ∧ b) ∧ c ===>
                                      ∀ (a b c : Prop), c ∧ ¬ (a ∧ b)

-- c ∧ ¬ (a ∨ b) ===> c ∧ ¬ (a ∨ b)
#testOptimize [ "AndNegUnchanged_4" ] ∀ (a b c : Prop), c ∧ ¬ (a ∨ b) ===>
                                      ∀ (a b c : Prop), c ∧ ¬ (a ∨ b)

-- (a ∧ b) ∧ ¬ (c ∧ d) ===> ¬ (c ∧ d) ∧ (a ∧ b)
#testOptimize [ "AndNegUnchanged_5" ] ∀ (a b c d : Prop), (a ∧ b) ∧ ¬ (c ∧ d) ===>
                                      ∀ (a b c d : Prop), ¬ (c ∧ d) ∧ (a ∧ b)

-- ¬ a ∧ ¬ a ===> ¬ a
#testOptimize [ "AndNegUnchanged_6" ] ∀ (a : Prop), ¬ a ∧ ¬ a ===> ∀ (a : Prop), ¬ a

-- ¬ a ∧ ¬ b ==> ¬ a ∧ ¬ b
#testOptimize [ "AndNegUnchanged_7" ] ∀ (a b : Prop), (¬ a) ∧ ¬ b ===>
                                      ∀ (a b : Prop), (¬ a) ∧ ¬ b


/-! Test cases for simplification rule `true = e ∧ false = e ==> False`. -/

-- ∀ (a : Bool), true = a ∧ false = a ===> False
#testOptimize [ "AndNegBoolEq_1" ] ∀ (a : Bool), true = a ∧ false = a ===> False

-- ∀ (a : Bool), true = a ∧ a = false ===> False
#testOptimize [ "AndNegBoolEq_2" ] ∀ (a : Bool), true = a ∧ a = false ===> False

-- ∀ (a : Bool), a = true ∧ a = false ===> False
#testOptimize [ "AndNegBoolEq_3" ] ∀ (a : Bool), a = true ∧ a = false ===> False

-- ∀ (a : Bool), a = false ∧ a = true ===> False
#testOptimize [ "AndNegBoolEq_4" ] ∀ (a : Bool), a = false ∧ a = true ===> False

-- ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∧ c = true ===> False
#testOptimize [ "AndNegBoolEq_5" ]
  ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∧ c = true ===> False

-- ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∧ c = true ===> False
#testOptimize [ "AndNegBoolEq_6" ]
  ∀ (a b c : Bool), c = ((a && b) && !(b && a)) ∧ c = (b || !b) ===> False



/-! Test cases to ensure that simplification rule `true = e ∧ false = e ==> False`
    is not wrongly applied.
-/

-- ∀ (a b : Bool), true = a ∧ false = b ===> ∀ (a b : Bool), true = (a && !b)
#testOptimize [ "AndNegBoolEqUnchanged_1" ]
  ∀ (a b : Bool), true = a ∧ false = b ===> ∀ (a b : Bool), true = (a && !b)

-- ∀ (a b : Bool), true = a ∧ b = false ===> ∀ (a b : Bool), true = (a && !b)
#testOptimize [ "AndNegBoolEqUnchanged_2" ]
  ∀ (a b : Bool), true = a ∧ b = false ===> ∀ (a b : Bool), true = (a && !b)


-- ∀ (a b c : Bool), c = ((a && b) && (b && a)) ∧ c = true ===>
-- ∀ (a b c : Bool), c = (a && b) ∧ true = c
#testOptimize [ "AndNegBoolEqUnchanged_3" ]
  ∀ (a b c : Bool), c = ((a && b) && (b && a)) ∧ c = true ===>
  ∀ (a b c : Bool), c = (a && b) ∧ true = c



/-! Test cases for simplification rule `e1 ∧ e2 ==> e1 (if e1 =ₚₜᵣ e2)`. -/

-- a ∧ a ===> a
#testOptimize [ "AndSubsumption_1" ] ∀ (a : Prop), a ∧ a ===> ∀ (a : Prop), a

-- (a ∧ a) = a ===> True
#testOptimize [ "AndSubsumption_2" ] ∀ (a : Prop), (a ∧ a) = a ===> True

-- (a ∧ b) ∧ (b ∧ a) ===> a ∧ b
#testOptimize [ "AndSubsumption_3" ] ∀ (a b : Prop), (a ∧ b) ∧ (b ∧ a) ===> ∀ (a b : Prop), a ∧ b

-- ((b ∨ b) ∧ a) ∧ (a ∧ b) ===> a ∧ b
#testOptimize [ "AndSubsumption_4" ] ∀ (a b : Prop), ((b ∨ b) ∧ a) ∧ (a ∧ b) ===> ∀ (a b : Prop), a ∧ b

-- ((b ∨ b) ∧ a) ∧ ((a ∧ a) ∧ b) ===> a ∧ b
#testOptimize [ "AndSubsumption_5" ] ∀ (a b : Prop), ((b ∨ b) ∧ a) ∧ ((a ∧ a) ∧ b) ===> ∀ (a b : Prop), a ∧ b


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
    is not applied wrongly.
     - `False ∧ e ==> False`
     - `True ∧ e ==> e`
     - `e1 ∧ e2 ==> e1 (if e1 =ₚₜᵣ e2)`
-/

-- a ∧ b ===> a ∧ b
#testOptimize [ "AndUnchanged_1"] ∀ (a b : Prop), a ∧ b ===> ∀ (a b : Prop), a ∧ b

-- (a ∧ c) ∧ (b ∨ d) ===> (a ∧ c) ∧ (b ∨ d)
#testOptimize [ "AndUnchanged_2" ] ∀ (a b c d : Prop), (a ∧ c) ∧ (b ∨ d) ===>
                                   ∀ (a b c d : Prop), (a ∧ c) ∧ (b ∨ d)


/-! Test cases for normalization rule `e1 ∧ e2 ==> e2 ∧ e1 (if e2 <ₒ e1)`. -/

-- a ∧ b = a ∧ b ===> True
#testOptimize [ "AndCommut_1" ] ∀ (a b : Prop), (a ∧ b) = (a ∧ b) ===> True

-- a ∧ b = b ∧ a ===> True
#testOptimize [ "AndCommut_2" ] ∀ (a b : Prop), (a ∧ b) = (b ∧ a) ===> True

-- b ∧ a ===> a ∧ b (when `a` declared first)
#testOptimize [ "AndCommut_3" ] ∀ (a b : Prop), b ∧ a ===> ∀ (a b : Prop), a ∧ b

-- (a ∧ (b ∧ c)) = ((c ∧ b) ∧ a) ===> True
#testOptimize [ "AndCommut_4" ] ∀ (a b c : Prop), (a ∧ (b ∧ c)) = ((c ∧ b) ∧ a) ===> True


/-! Test cases for simplification rule `e1 ∧ e2 ==> False (if isNotRelNumOf e1 e2 ∨ isNotRelNumOf e2 e1)`,
    i.e., `N < a ∧ a < "N + 1" ==> False` (with Type(a) ∈ [Nat, Int]): the two literal bounds are
    complementary (`a < "N + 1"` is the normal form of `¬ (N < a)`). On `Nat`, `a < 1` is normalized
    to `0 = a`, hence the case `N = 0` is `0 < a ∧ 0 = a ==> False`. -/

-- 5 < a ∧ a < 6 ===> False (with Type(a) = Nat)
#testOptimize [ "AndNotRelNum_1" ] ∀ (a : Nat), 5 < a ∧ a < 6 ===> False

-- a < 6 ∧ 5 < a ===> False (with Type(a) = Nat)
#testOptimize [ "AndNotRelNum_2" ] ∀ (a : Nat), a < 6 ∧ 5 < a ===> False

-- (5 < a ∧ a < 6) = False ===> True (with Type(a) = Nat)
#testOptimize [ "AndNotRelNum_3" ] ∀ (a : Nat), (5 < a ∧ a < 6) = False ===> True

-- 5 < a + b ∧ a + b < 6 ===> False (with Type(a) = Nat)
#testOptimize [ "AndNotRelNum_4" ] ∀ (a b : Nat), 5 < a + b ∧ a + b < 6 ===> False

-- 5 < a ∧ a < 6 ===> False (with Type(a) = Int)
#testOptimize [ "AndNotRelNum_5" ] ∀ (a : Int), 5 < a ∧ a < 6 ===> False

-- a < 6 ∧ 5 < a ===> False (with Type(a) = Int)
#testOptimize [ "AndNotRelNum_6" ] ∀ (a : Int), a < 6 ∧ 5 < a ===> False

-- -1 < a ∧ a < 0 ===> False (with Type(a) = Int)
#testOptimize [ "AndNotRelNum_7" ] ∀ (a : Int), -1 < a ∧ a < 0 ===> False

-- -6 < a ∧ a < -5 ===> False (with Type(a) = Int)
#testOptimize [ "AndNotRelNum_8" ] ∀ (a : Int), -6 < a ∧ a < -5 ===> False

-- 5 < a ∧ a ≤ 5 ===> False (with Type(a) = Nat)
-- NOTE: `a ≤ 5` is normalized to `a < 6` beforehand
#testOptimize [ "AndNotRelNum_9" ] ∀ (a : Nat), 5 < a ∧ a ≤ 5 ===> False

-- 5 ≤ a ∧ a < 5 ===> False (with Type(a) = Int)
-- NOTE: `5 ≤ a` is normalized to `4 < a` beforehand
#testOptimize [ "AndNotRelNum_10" ] ∀ (a : Int), 5 ≤ a ∧ a < 5 ===> False

-- 5 < 2 + a ∧ 2 + a < 6 ===> False (with Type(a) = Nat)
-- NOTE: the operands are normalized to `3 < a` and `a < 4` beforehand
#testOptimize [ "AndNotRelNum_11" ] ∀ (a : Nat), 5 < 2 + a ∧ 2 + a < 6 ===> False

-- (5 < a ∧ a < 6) ∧ c ===> False
#testOptimize [ "AndNotRelNum_12" ] ∀ (a : Nat) (c : Prop), (5 < a ∧ a < 6) ∧ c ===> False

-- c ∧ (a < 6 ∧ 5 < a) ===> False
#testOptimize [ "AndNotRelNum_13" ] ∀ (a : Nat) (c : Prop), c ∧ (a < 6 ∧ 5 < a) ===> False

-- (5 < a ∧ a < 6) ∨ c ===> c
#testOptimize [ "AndNotRelNum_14" ] ∀ (a : Nat) (c : Prop), (5 < a ∧ a < 6) ∨ c ===> ∀ (c : Prop), c

-- 0 < a ∧ a < 1 ===> False (with Type(a) = Nat)
-- NOTE: `a < 1` is normalized to `0 = a` beforehand
#testOptimize [ "AndNotRelNum_15" ] ∀ (a : Nat), 0 < a ∧ a < 1 ===> False

-- 0 = a ∧ 0 < a ===> False (with Type(a) = Nat)
#testOptimize [ "AndNotRelNum_16" ] ∀ (a : Nat), 0 = a ∧ 0 < a ===> False

-- a ≠ 0 ∧ a = 0 ===> False (with Type(a) = Nat)
-- NOTE: `a ≠ 0` is normalized to `0 < a` and `a = 0` to `0 = a` beforehand
#testOptimize [ "AndNotRelNum_17" ] ∀ (a : Nat), a ≠ 0 ∧ a = 0 ===> False

-- 0 < a + b ∧ 0 = a + b ===> False (with Type(a) = Nat)
#testOptimize [ "AndNotRelNum_18" ] ∀ (a b : Nat), 0 < a + b ∧ 0 = a + b ===> False


/-! Test cases for simplification rules `e1 ∧ e2 ==> e1 (if isEqRelNum e1 e2)` and
    `e1 ∧ e2 ==> e2 (if isEqRelNum e2 e1)`, i.e., `a < b ∧ ¬ (a = b) ==> a < b` (with Type(a) ∈ [Nat, Int]). -/

-- a < b ∧ ¬ (a = b) ===> a < b (with Type(a) = Nat)
#testOptimize [ "AndEqRelNum_1" ] ∀ (a b : Nat), a < b ∧ ¬ (a = b) ===> ∀ (a b : Nat), a < b

-- a < b ∧ ¬ (b = a) ===> a < b (with Type(a) = Nat)
#testOptimize [ "AndEqRelNum_2" ] ∀ (a b : Nat), a < b ∧ ¬ (b = a) ===> ∀ (a b : Nat), a < b

-- ¬ (a = b) ∧ a < b ===> a < b (with Type(a) = Nat)
#testOptimize [ "AndEqRelNum_3" ] ∀ (a b : Nat), ¬ (a = b) ∧ a < b ===> ∀ (a b : Nat), a < b

-- a < b ∧ a ≠ b ===> a < b (with Type(a) = Nat)
#testOptimize [ "AndEqRelNum_4" ] ∀ (a b : Nat), a < b ∧ a ≠ b ===> ∀ (a b : Nat), a < b

-- a < b ∧ ¬ (a = b) ===> a < b (with Type(a) = Int)
#testOptimize [ "AndEqRelNum_5" ] ∀ (a b : Int), a < b ∧ ¬ (a = b) ===> ∀ (a b : Int), a < b

-- b ≠ a ∧ a < b ===> a < b (with Type(a) = Int)
#testOptimize [ "AndEqRelNum_6" ] ∀ (a b : Int), b ≠ a ∧ a < b ===> ∀ (a b : Int), a < b

-- a + 1 < b ∧ ¬ (a + 1 = b) ===> a + 1 < b (with Type(a) = Nat)
#testOptimize [ "AndEqRelNum_7" ] (norm-result: 1)
  ∀ (a b : Nat), a + 1 < b ∧ ¬ (a + 1 = b) ===> ∀ (a b : Nat), Nat.add 1 a < b

-- 5 < a ∧ ¬ (5 = a) ===> 5 < a (with Type(a) = Nat)
#testOptimize [ "AndEqRelNum_8" ] (norm-result: 1) ∀ (a : Nat), 5 < a ∧ ¬ (5 = a) ===> ∀ (a : Nat), 5 < a

-- (a < b ∧ ¬ (a = b)) = (a < b) ===> True (with Type(a) = Int)
#testOptimize [ "AndEqRelNum_9" ] ∀ (a b : Int), (a < b ∧ ¬ (a = b)) = (a < b) ===> True

-- (a < b ∧ ¬ (a = b)) ∧ c ===> a < b ∧ c (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "AndEqRelNum_10" ] ∀ (a b : Nat) (c : Prop), (a < b ∧ ¬ (a = b)) ∧ c ===> ∀ (a b : Nat) (c : Prop), c ∧ a < b


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
     - `N < a ∧ a < "N + 1" ==> False` (with Type(a) ∈ [Nat, Int])
     - `a < b ∧ ¬ (a = b) ==> a < b` (with Type(a) ∈ [Nat, Int])
-/

-- 5 < a ∧ a < 7 ===> a < 7 ∧ 5 < a (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "AndRelNumUnchanged_1" ] (norm-result: 1)
  ∀ (a : Nat), 5 < a ∧ a < 7 ===> ∀ (a : Nat), a < 7 ∧ 5 < a

-- 5 < a ∧ b < 6 ===> b < 6 ∧ 5 < a (with Type(a) = Type(b) = Nat)
#testOptimize [ "AndRelNumUnchanged_2" ] (norm-result: 1)
  ∀ (a b : Nat), 5 < a ∧ b < 6 ===> ∀ (a b : Nat), b < 6 ∧ 5 < a

-- 5 < a ∧ a < 7 ===> a < 7 ∧ 5 < a (with Type(a) = Int)
#testOptimize [ "AndRelNumUnchanged_3" ] (norm-result: 1)
  ∀ (a : Int), 5 < a ∧ a < 7 ===> ∀ (a : Int), a < Int.ofNat 7 ∧ Int.ofNat 5 < a

-- a < b ∧ b < a + 1 ===> False (with Type(a) = Nat)
-- NOTE: the rule requires literal bounds; here `b < 1 + a` is normalized to `¬ (a < b)` beforehand
--       (see rule `a < 1 + b ==> ¬ (b < a)`) and `e ∧ ¬ e ==> False` applies instead
#testOptimize [ "AndRelNumUnchanged_4" ] ∀ (a b : Nat), a < b ∧ b < a + 1 ===> False

-- 0 < a ∧ 1 = a ===> 1 = a ∧ 0 < a (with Type(a) = Nat)
-- NOTE: the `N = 0` case requires the equality `0 = a`
#testOptimize [ "AndRelNumUnchanged_9" ] (norm-result: 1) ∀ (a : Nat), 0 < a ∧ 1 = a ===> ∀ (a : Nat), 1 = a ∧ 0 < a

-- 0 < a ∧ 0 = a ===> 0 = a ∧ 0 < a (with Type(a) = Int)
-- NOTE: the `N = 0` case only applies to `Nat`
#testOptimize [ "AndRelNumUnchanged_10" ] (norm-result: 1)
  ∀ (a : Int), 0 < a ∧ 0 = a ===> ∀ (a : Int), Int.ofNat 0 = a ∧ Int.ofNat 0 < a

-- a < b ∧ ¬ (a = c) ===> a < b ∧ ¬ (a = c) (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "AndRelNumUnchanged_5" ] ∀ (a b c : Nat), a < b ∧ ¬ (a = c) ===> ∀ (a b c : Nat), ¬ (a = c) ∧ a < b

-- a < b ∧ ¬ (b < a) ===> a < b ∧ ¬ (b < a) (with Type(a) = Nat)
#testOptimize [ "AndRelNumUnchanged_6" ] ∀ (a b : Nat), a < b ∧ ¬ (b < a) ===> ∀ (a b : Nat), ¬ (b < a) ∧ a < b

-- x < y ∧ ¬ (x = y) ===> x < y ∧ ¬ (x = y) (with Type(x) = Type(y) = α)
#testOptimize [ "AndRelNumUnchanged_7" ]
  ∀ (α : Type) [LT α] (x y : α), x < y ∧ ¬ (x = y) ===> ∀ (α : Type) [LT α] (x y : α), ¬ (x = y) ∧ x < y

-- s < t ∧ ¬ (s = t) ===> s < t ∧ ¬ (s = t) (with Type(s) = Type(t) = String)
#testOptimize [ "AndRelNumUnchanged_8" ] ∀ (s t : String), s < t ∧ ¬ (s = t) ===> ∀ (s t : String), ¬ (s = t) ∧ s < t


end Test.OptimizeAnd
