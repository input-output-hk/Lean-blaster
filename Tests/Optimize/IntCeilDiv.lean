import Tests.Utils

open Lean Elab Command Term
namespace Tests.IntCeilDiv

-- Check the arithmetic identity independently of Blaster.
theorem ceilDiv (x y : Int) (hy : 0 < y) : 1 + (x - 1).fdiv y = -((-x).fdiv y) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have lo : -((x - 1) / y) - 1 ≤ (-x) / y := by
    rw [Int.le_ediv_iff_mul_le hy, Int.sub_mul, Int.neg_mul, Int.one_mul]
    have := Int.lt_ediv_mul (x - 1) hy
    omega
  have hi : (-x) / y < -((x - 1) / y) := by
    rw [Int.ediv_lt_iff_lt_mul hy, Int.neg_mul]
    have := Int.ediv_mul_le (x - 1) (show y ≠ 0 by omega)
    omega
  omega

theorem shiftedCeilDiv (x y : Int) (hy : 0 < y) : (x + y - 1).fdiv y = -((-x).fdiv y) := by
  have shift := Int.add_mul_fdiv_right (x - 1) 1 (show y ≠ 0 by omega)
  rw [Int.one_mul, show x - 1 + y = x + y - 1 by omega] at shift
  rw [shift, Int.add_comm, ceilDiv x y hy]

-- A nested divisor of the form -floor(n / d) is positive with
-- the appropriate signs. The optimizer obtains n < 0 from a < b for n = a - b.
theorem positiveWidth (a b d : Int) (h : a < b) (hd : 0 < d) :
    0 < -((a - b).fdiv d) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have := Int.ediv_neg_of_neg_of_pos (show a - b < 0 by omega) hd
  omega

#testOptimize ["PositiveDivisor"]
  ∀ x y : Int, 0 < y → 1 + (x - 1).fdiv y = -((-x).fdiv y) ===> True

#testOptimize ["LiteralDivisor"]
  ∀ x : Int, (x - 1).fdiv 7 + 1 = -((-x).fdiv 7) ===> True

#testOptimize ["NestedCeiling"]
  ∀ x a b d : Int, a < b ∧ 0 < d →
    1 + (x - 1).fdiv (1 + (b - a - 1).fdiv d) = -((-x).fdiv (-((a - b).fdiv d))) ===> True

#testOptimize ["NegativeProduct"]
  ∀ x y d : Int, 0 < d →
    1 + (x * (-y) - 1).fdiv d = -((x * y).fdiv d) ===> True

#testOptimize ["ShiftedCeiling"]
  ∀ x y : Int, 0 < y → (x + y - 1).fdiv y = -((-x).fdiv y) ===> True

#testOptimize ["ShiftedReordered"]
  ∀ x y : Int, 0 < y → (y + x - 1).fdiv y = 1 + (x - 1).fdiv y ===> True

#testOptimize ["ShiftedSubtractFirst"]
  ∀ x y : Int, 0 < y → (x - 1 + y).fdiv y = -((-x).fdiv y) ===> True

#testOptimize ["ShiftedGrouped"]
  ∀ x y : Int, 0 < y → (x + (y - 1)).fdiv y = -((-x).fdiv y) ===> True

#testOptimize ["ShiftedLiteral"]
  ∀ x : Int, (x + 7 - 1).fdiv 7 = -((-x).fdiv 7) ===> True

#testOptimize ["ShiftedNested"]
  ∀ x a b d : Int, a < b ∧ 0 < d →
    let w := (b - a + d - 1).fdiv d
    (x + w - 1).fdiv w = -((-x).fdiv (-((a - b).fdiv d))) ===> True

#testOptimize ["ShiftedUnknownSign"] (norm-result: 1)
  ∀ x y : Int, (x + y - 1).fdiv y = -((-x).fdiv y) ===>
  ∀ x y : Int, Int.neg (Int.fdiv (Int.neg x) y) =
    Int.fdiv (Int.add (Int.negSucc 0) (Int.add x y)) y

#testOptimize ["ShiftedNegativeDivisor"] (norm-result: 1)
  ∀ x : Int, (x + (-2) - 1).fdiv (-2) = -((-x).fdiv (-2)) ===>
  ∀ x : Int, Int.neg (Int.fdiv (Int.neg x) (Int.negSucc 1)) =
    Int.fdiv (Int.add (Int.negSucc 2) x) (Int.negSucc 1)

#testOptimize ["ShiftedDifferentDivisor"] (norm-result: 1)
  ∀ x y z : Int, 0 < y → (x + z - 1).fdiv y = -((-x).fdiv y) ===>
  ∀ x y z : Int, Int.ofNat 0 < y → Int.neg (Int.fdiv (Int.neg x) y) =
    Int.fdiv (Int.add (Int.negSucc 0) (Int.add x z)) y

#testOptimize ["ShiftedZeroDivisor"]
  ∀ x : Int, (x + 0 - 1).fdiv 0 = 0 ===> True

#testOptimize ["ShiftedNonzeroOnly"] (norm-result: 1)
  ∀ x y : Int, y ≠ 0 → (x + y - 1).fdiv y = -((-x).fdiv y) ===>
  ∀ x y : Int, ¬ Int.ofNat 0 = y → Int.neg (Int.fdiv (Int.neg x) y) =
    Int.fdiv (Int.add (Int.negSucc 0) (Int.add x y)) y

-- Leave the formula intact unless the divisor is strictly positive.
#testOptimize ["UnknownSign"] (norm-result: 1)
  ∀ x y : Int, 1 + (x - 1).fdiv y = -((-x).fdiv y) ===>
  ∀ x y : Int, Int.neg (Int.fdiv (Int.neg x) y) =
    Int.add (Int.ofNat 1) (Int.fdiv (Int.add (Int.negSucc 0) x) y)

#testOptimize ["NonzeroOnly"] (norm-result: 1)
  ∀ x y : Int, y ≠ 0 → 1 + (x - 1).fdiv y = -((-x).fdiv y) ===>
  ∀ x y : Int, ¬ Int.ofNat 0 = y → Int.neg (Int.fdiv (Int.neg x) y) =
    Int.add (Int.ofNat 1) (Int.fdiv (Int.add (Int.negSucc 0) x) y)

#testOptimize ["NegativeDivisor"] (norm-result: 1)
  ∀ x : Int, 1 + (x - 1).fdiv (-2) = -((-x).fdiv (-2)) ===>
  ∀ x : Int, Int.neg (Int.fdiv (Int.neg x) (Int.negSucc 1)) =
    Int.add (Int.ofNat 1) (Int.fdiv (Int.add (Int.negSucc 0) x) (Int.negSucc 1))

#testOptimize ["ZeroDivisor"]
  ∀ x : Int, 1 + (x - 1).fdiv 0 = -((-x).fdiv 0) ===> False

-- No strict order between a and b, so the derived divisor may be zero.
#testOptimize ["UnknownWidth"] (norm-result: 1)
  ∀ x a b d : Int, 0 < d →
    1 + (x - 1).fdiv (-((a - b).fdiv d)) = -((-x).fdiv (-((a - b).fdiv d))) ===>
  ∀ x a b d : Int, Int.ofNat 0 < d →
    Int.neg (Int.fdiv (Int.neg x) (Int.neg (Int.fdiv (Int.add a (Int.neg b)) d))) =
      Int.add (Int.ofNat 1) (Int.fdiv (Int.add (Int.negSucc 0) x)
        (Int.neg (Int.fdiv (Int.add a (Int.neg b)) d)))

end Tests.IntCeilDiv
