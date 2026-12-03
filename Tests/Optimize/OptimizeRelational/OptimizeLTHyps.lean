import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Test.OptimizeLTHyps

/-! ## Test objectives to validate the simplification rules on `LT.lt` relying on the hypothesis
    context only (see `predCstLTInHyp`, `intZeroLtSum?` and `natZeroLtSumReduce?` in `optimizeLT`):
      - N < e ==> False (if e < N := _ ∈ hypothesisContext.hypothesisMap ∧ Type(e) ∈ [Nat, Int])
      - 0 < x + y ==> True (if Type(x) = Int ∧ geqZeroIntInHyps x ∧ gtZeroIntInHyps y)
      - 0 < x + y ==> True (if Type(x) = Int ∧ gtZeroIntInHyps x ∧ geqZeroIntInHyps y)
      - 0 < x + y ==> False (if Type(x) = Int ∧ ltZeroIntInHyps x ∧ leqZeroIntInHyps y)
      - 0 < x + y ==> False (if Type(x) = Int ∧ leqZeroIntInHyps x ∧ ltZeroIntInHyps y)
      - x + y < 0 ==> False (if Type(x) = Int ∧ geqZeroIntInHyps x ∧ gtZeroIntInHyps y)
      - x + y < 0 ==> False (if Type(x) = Int ∧ gtZeroIntInHyps x ∧ geqZeroIntInHyps y)
      - x + y < 0 ==> True (if Type(x) = Int ∧ ltZeroIntInHyps x ∧ leqZeroIntInHyps y)
      - x + y < 0 ==> True (if Type(x) = Int ∧ leqZeroIntInHyps x ∧ ltZeroIntInHyps y)
      - 0 < x + y ==> True (if Type(x) = Nat ∧ (nonZeroNatInHyps x ∨ nonZeroNatInHyps y))

    NOTE: the hypotheses are introduced with implications; a conclusion simplified to `False`
    therefore yields the negation of the hypotheses, e.g., `h1 → h2 → False ==> h1 → ¬ h2`.
    `x ≤ N` is normalized to `x < "N + 1"`, `N ≤ x` to `"N - 1" < x`, `0 ≤ x` to `-1 < x` and
    `x ≤ 0` to `x < 1` on `Int` (`0 = x` on `Nat`). A hypothesis `x < N` also adds the derived
    facts `¬ ("N - 1" < x)` and `x < "N + 1"` to the hypothesis map (see `addRelNatFacts` and
    `addRelIntFacts`).
-/

/-! Test cases for simplification rule `N < e ==> False (if e < N ∈ hypothesisMap)`. -/

-- ∀ (x : Nat), x ≤ 4 → 5 < x ===> ∀ (x : Nat), 4 < x
-- the conclusion is `False`, and `¬ (4 < x) → False ==> 4 < x`
#testOptimize [ "LTPredCst_1" ] (norm-result: 1) ∀ (x : Nat), x ≤ 4 → 5 < x ===> ∀ (x : Nat), 4 < x

-- ∀ (x : Nat), ¬ (0 < x) → 1 < x ===> ∀ (x : Nat), 0 < x
#testOptimize [ "LTPredCst_2" ] (norm-result: 1) ∀ (x : Nat), ¬ (0 < x) → 1 < x ===> ∀ (x : Nat), 0 < x

-- ∀ (x : Int), x ≤ 4 → 5 < x ===> ∀ (x : Int), 4 < x
#testOptimize [ "LTPredCst_3" ] (norm-result: 1) ∀ (x : Int), x ≤ 4 → 5 < x ===> ∀ (x : Int), Int.ofNat 4 < x

-- ∀ (x : Int), x ≤ -4 → -3 < x ===> ∀ (x : Int), -4 < x
#testOptimize [ "LTPredCst_4" ] (norm-result: 1) ∀ (x : Int), x ≤ -4 → -3 < x ===> ∀ (x : Int), Int.negSucc 3 < x

-- ∀ (x : Int), x ≤ -1 → 0 < x ===> ∀ (x : Int), -1 < x
#testOptimize [ "LTPredCst_5" ] (norm-result: 1) ∀ (x : Int), x ≤ -1 → 0 < x ===> ∀ (x : Int), Int.negSucc 0 < x

-- ∀ (x y : Nat), x + y ≤ 4 → 5 < x + y ===> ∀ (x y : Nat), 4 < x + y
#testOptimize [ "LTPredCst_6" ] (norm-result: 1)
  ∀ (x y : Nat), x + y ≤ 4 → 5 < x + y ===> ∀ (x y : Nat), 4 < Nat.add x y

-- ∀ (x : Nat), x ≤ 4 → 6 < x ===> ∀ (x : Nat), ¬ (4 < x) → 6 < x
-- NOTE: x < 6 added to hypothesis map via normalization of `x ≤ 4` to `x < 5` and introducing of facts
-- ¬ (5 < x), which infer fact `x < 6`.
#testOptimize [ "LTPredCst_7" ] (norm-result: 1) ∀ (x : Nat), x ≤ 4 → 6 < x ===> ∀ (x : Nat), 4 < x

-- ∀ (x : Nat), 5 < x → x ≤ 4 ===> ∀ (x : Nat), x < 6
-- NOTE: x ≤ 4 is normalized to `x < 5` and `¬ x < 5` is added as fact in hypothesis map.
-- So the goal is reduced to False and subsequently ¬ (5 < x) is normalized to x < 6
#testOptimize [ "LTPredCst_8" ] (norm-result: 1) ∀ (x : Nat), 5 < x → x ≤ 4 ===> ∀ (x : Nat), x < 6

-- ∀ (x : Nat), x < 5 → 5 < x ===> ∀ (x : Nat), 4 < x
-- the hypothesis is already in normal form; the conclusion is `False`, and `x < 5 → False ==> 4 < x`
#testOptimize [ "LTPredCst_9" ] (norm-result: 1) ∀ (x : Nat), x < 5 → 5 < x ===> ∀ (x : Nat), 4 < x

-- ∀ (x : Nat), x < 5 → 6 < x ===> ∀ (x : Nat), 4 < x
-- `x < 6` is derived from the hypothesis `x < 5`
#testOptimize [ "LTPredCst_10" ] (norm-result: 1) ∀ (x : Nat), x < 5 → 6 < x ===> ∀ (x : Nat), 4 < x

-- ∀ (x : Nat), x < 5 → 4 < x ===> ∀ (x : Nat), 4 < x
-- `¬ (4 < x)` is derived from the hypothesis `x < 5`: the conclusion is `False`
#testOptimize [ "LTPredCst_11" ] (norm-result: 1) ∀ (x : Nat), x < 5 → 4 < x ===> ∀ (x : Nat), 4 < x

-- ∀ (x : Nat), x < 1 → 1 < x ===> ∀ (x : Nat), 0 < x
-- `x < 1` is normalized to `0 = x`, which substitutes `x` by `0` in the conclusion
#testOptimize [ "LTPredCst_12" ] (norm-result: 1) ∀ (x : Nat), x < 1 → 1 < x ===> ∀ (x : Nat), 0 < x

-- ∀ (x y : Nat), x + y < 5 → 5 < x + y ===> ∀ (x y : Nat), 4 < x + y
#testOptimize [ "LTPredCst_13" ] (norm-result: 1)
  ∀ (x y : Nat), x + y < 5 → 5 < x + y ===> ∀ (x y : Nat), 4 < Nat.add x y

-- ∀ (x : Nat), 2 * x < 5 → 5 < 2 * x ===> ∀ (x : Nat), 4 < 2 * x
#testOptimize [ "LTPredCst_14" ] (norm-result: 1)
  ∀ (x : Nat), 2 * x < 5 → 5 < 2 * x ===> ∀ (x : Nat), 4 < Nat.mul 2 x

-- ∀ (x : Nat), x < 5 → 5 < x → x = 0 ===> True
-- the second hypothesis is `False`
#testOptimize [ "LTPredCst_15" ] ∀ (x : Nat), x < 5 → 5 < x → x = 0 ===> True

-- ∀ (x : Int), x < 5 → 5 < x ===> ∀ (x : Int), 4 < x
#testOptimize [ "LTPredCst_16" ] (norm-result: 1) ∀ (x : Int), x < 5 → 5 < x ===> ∀ (x : Int), Int.ofNat 4 < x

-- ∀ (x : Int), x < 5 → 6 < x ===> ∀ (x : Int), 4 < x
-- `x < 6` is derived from the hypothesis `x < 5`
#testOptimize [ "LTPredCst_17" ] (norm-result: 1) ∀ (x : Int), x < 5 → 6 < x ===> ∀ (x : Int), Int.ofNat 4 < x

-- ∀ (x : Int), x < -3 → -3 < x ===> ∀ (x : Int), -4 < x
#testOptimize [ "LTPredCst_18" ] (norm-result: 1) ∀ (x : Int), x < -3 → -3 < x ===> ∀ (x : Int), Int.negSucc 3 < x

-- ∀ (x : Int), x < 0 → 0 < x ===> ∀ (x : Int), -1 < x
#testOptimize [ "LTPredCst_19" ] (norm-result: 1) ∀ (x : Int), x < 0 → 0 < x ===> ∀ (x : Int), Int.negSucc 0 < x

-- ∀ (x : Nat), x < 5 → ¬ (4 < x) ===> True
-- the conclusion is normalized to `x < 5`, which is in the hypothesis map
#testOptimize [ "LTPredCst_20" ] ∀ (x : Nat), x < 5 → ¬ (4 < x) ===> True

-- ∀ (x : Nat), x < 5 → x < 6 ===> True
-- `x < 6` is derived from the hypothesis `x < 5`
#testOptimize [ "LTPredCst_21" ] ∀ (x : Nat), x < 5 → x < 6 ===> True


/-! Test cases for simplification rules `0 < x + y` and `x + y < 0` with `Type(x) = Int`. -/

-- ∀ (x y : Int), 0 ≤ x → 0 < y → 0 < x + y ===> True
#testOptimize [ "IntZeroLtSum_1" ] ∀ (x y : Int), 0 ≤ x → 0 < y → 0 < x + y ===> True

-- ∀ (x y : Int), 0 < x → 0 ≤ y → 0 < x + y ===> True
#testOptimize [ "IntZeroLtSum_2" ] ∀ (x y : Int), 0 < x → 0 ≤ y → 0 < x + y ===> True

-- ∀ (x y : Int), 0 < y → 0 ≤ x → 0 < x + y ===> True
-- the order of the hypotheses is irrelevant
#testOptimize [ "IntZeroLtSum_3" ] ∀ (x y : Int), 0 < y → 0 ≤ x → 0 < x + y ===> True

-- ∀ (x y : Int), 0 < x → 0 < y → 0 < x + y ===> True
-- `0 < x` also satisfies `geqZeroIntInHyps x` through the derived facts
#testOptimize [ "IntZeroLtSum_4" ] ∀ (x y : Int), 0 < x → 0 < y → 0 < x + y ===> True

-- ∀ (x y : Int), x ≤ 0 → y < 0 → 0 < x + y ===> ∀ (x y : Int), x < 1 → Int.negSucc 0 < y
-- the conclusion is `False`
#testOptimize [ "IntZeroLtSum_5" ] (norm-result: 1)
  ∀ (x y : Int), x ≤ 0 → y < 0 → 0 < x + y ===> ∀ (x y : Int), x < 1 → Int.negSucc 0 < y

-- ∀ (x y : Int), x < 0 → y ≤ 0 → 0 < x + y ===> ∀ (x y : Int), x < 0 → 0 < y
-- the conclusion is `False`, and `¬ (¬ (0 < y)) ==> 0 < y`
#testOptimize [ "IntZeroLtSum_6" ] (norm-result: 1)
  ∀ (x y : Int), x < 0 → y ≤ 0 → 0 < x + y ===> ∀ (x y : Int), x < Int.ofNat 0 → Int.ofNat 0 < y

-- ∀ (x y : Int), 0 ≤ x → 0 < y → x + y < 0 ===> ∀ (x y : Int), Int.negSucc 0 < x → y < 1
#testOptimize [ "IntSumLtZero_1" ] (norm-result: 1)
  ∀ (x y : Int), 0 ≤ x → 0 < y → x + y < 0 ===> ∀ (x y : Int), Int.negSucc 0 < x → y < 1

-- ∀ (x y : Int), 0 < x → 0 ≤ y → x + y < 0 ===> ∀ (x y : Int), 0 < x → y < 0
#testOptimize [ "IntSumLtZero_2" ] (norm-result: 1)
  ∀ (x y : Int), 0 < x → 0 ≤ y → x + y < 0 ===> ∀ (x y : Int), Int.ofNat 0 < x → y < Int.ofNat 0

-- ∀ (x y : Int), x ≤ 0 → y < 0 → x + y < 0 ===> True
#testOptimize [ "IntSumLtZero_3" ] ∀ (x y : Int), x ≤ 0 → y < 0 → x + y < 0 ===> True

-- ∀ (x y : Int), x < 0 → y ≤ 0 → x + y < 0 ===> True
#testOptimize [ "IntSumLtZero_4" ] ∀ (x y : Int), x < 0 → y ≤ 0 → x + y < 0 ===> True

-- ∀ (x y : Int), y ≤ 0 → x < 0 → x + y < 0 ===> True
-- the order of the hypotheses is irrelevant
#testOptimize [ "IntSumLtZero_5" ] ∀ (x y : Int), y ≤ 0 → x < 0 → x + y < 0 ===> True


/-! Test cases for simplification rule `0 < x + y ==> True (if Type(x) = Nat ∧ (nonZeroNatInHyps x ∨ nonZeroNatInHyps y))`. -/

-- ∀ (x y : Nat), x ≠ 0 → 0 < x + y ===> True
-- `x ≠ 0` is normalized to `¬ (0 = x)`
#testOptimize [ "NatZeroLtSum_1" ] ∀ (x y : Nat), x ≠ 0 → 0 < x + y ===> True

-- ∀ (x y : Nat), ¬ (0 = y) → 0 < x + y ===> True
#testOptimize [ "NatZeroLtSum_2" ] ∀ (x y : Nat), ¬ (0 = y) → 0 < x + y ===> True

-- ∀ (x y : Nat), 0 < x → 0 < x + y ===> True
-- `0 < x` also satisfies `nonZeroNatInHyps x` through the derived facts
#testOptimize [ "NatZeroLtSum_3" ] ∀ (x y : Nat), 0 < x → 0 < x + y ===> True

-- ∀ (x y z : Nat), z ≠ 0 → 0 < x + (y + z) ===> True
-- the sum is normalized to `x + (y + z)` where `y + z` is not zero
#testOptimize [ "NatZeroLtSum_4" ] ∀ (x y z : Nat), ¬ (0 = y + z) → 0 < x + (y + z) ===> True


/-! Test cases to ensure that the hypothesis based rules are not applied without the required hypotheses. -/

-- ∀ (x : Nat), x ≤ 4 → 3 < x ===> ∀ (x : Nat), x < 5 → 3 < x
-- `x < 3` is not in the hypothesis map
#testOptimize [ "HypsNoNorm_1" ] (norm-result: 1) ∀ (x : Nat), x ≤ 4 → 3 < x ===> ∀ (x : Nat), x < 5 → 3 < x

-- ∀ (x : Int), x ≤ 4 → 7 < x ===> ∀ (x : Int), x < 5 → 7 < x
#testOptimize [ "HypsNoNorm_2" ] (norm-result: 1)
  ∀ (x : Int), x ≤ 4 → 7 < x ===> ∀ (x : Int), x < 5 → Int.ofNat 7 < x

-- ∀ (x : Nat), 5 < x → x ≤ 3 ===> ∀ (x : Nat), 5 < x → x < 4
#testOptimize [ "HypsNoNorm_3" ] (norm-result: 1) ∀ (x : Nat), 5 < x → x ≤ 3 ===> ∀ (x : Nat), 5 < x → x < 4

-- ∀ (x : Nat), 5 < x ===> ∀ (x : Nat), 5 < x
#testOptimize [ "HypsNoNorm_4" ] (norm-result: 1) ∀ (x : Nat), 5 < x ===> ∀ (x : Nat), 5 < x

-- ∀ (x y : Int), 0 ≤ x → 0 ≤ y → 0 < x + y ===>
-- ∀ (x y : Int), Int.negSucc 0 < x → Int.negSucc 0 < y → Int.ofNat 0 < Int.add x y
-- both summands may be zero
#testOptimize [ "HypsNoNorm_5" ] (norm-result: 1)
  ∀ (x y : Int), 0 ≤ x → 0 ≤ y → 0 < x + y ===>
  ∀ (x y : Int), Int.negSucc 0 < x → Int.negSucc 0 < y → Int.ofNat 0 < Int.add x y

-- ∀ (x y : Int), 0 < x + y ===> ∀ (x y : Int), 0 < x + y
#testOptimize [ "HypsNoNorm_6" ] (norm-result: 1)
  ∀ (x y : Int), 0 < x + y ===> ∀ (x y : Int), Int.ofNat 0 < Int.add x y

-- ∀ (x y : Int), x + y < 0 ===> ∀ (x y : Int), x + y < 0
#testOptimize [ "HypsNoNorm_7" ] (norm-result: 1)
  ∀ (x y : Int), x + y < 0 ===> ∀ (x y : Int), Int.add x y < Int.ofNat 0

-- ∀ (x y : Int), 0 ≤ x → 0 < y → 1 < x + y ===>
-- ∀ (x y : Int), Int.negSucc 0 < x → 0 < y → 1 < Int.add x y
#testOptimize [ "HypsNoNorm_8" ] (norm-result: 1)
  ∀ (x y : Int), 0 ≤ x → 0 < y → 1 < x + y ===>
  ∀ (x y : Int), Int.negSucc 0 < x → 0 < y → 1 < Int.add x y

-- ∀ (x y : Nat), 0 < x + y ===> ∀ (x y : Nat), 0 < x + y
#testOptimize [ "HypsNoNorm_9" ] (norm-result: 1) ∀ (x y : Nat), 0 < x + y ===> ∀ (x y : Nat), 0 < Nat.add x y

-- ∀ (x y : Nat), 0 = x → 0 < x + y ===> ∀ (x y : Nat), 0 = x → 0 < y
-- the hypothesis substitutes `x` by `0` in the conclusion (the rule is not applicable)
#testOptimize [ "HypsNoNorm_10" ] (norm-result: 1) ∀ (x y : Nat), 0 = x → 0 < x + y ===> ∀ (x y : Nat), 0 = x → 0 < y

-- ∀ (y : Int), 0 < y → 0 < 3 + y ===> ∀ (y : Int), 0 < y → -3 < y
-- the literal summand is moved to the left operand first (see rule `N1 < N2 + a ==> N1 "-" N2 < a`)
#testOptimize [ "HypsNoNorm_11" ] (norm-result: 1)
  ∀ (y : Int), 0 < y → 0 < 3 + y ===> ∀ (y : Int), Int.ofNat 0 < y → Int.negSucc 2 < y

-- ∀ (x : Nat), x < 5 → 7 < x ===> ∀ (x : Nat), x < 5 → 7 < x
-- neither `x < 7` nor `¬ (6 < x)` is in the hypothesis map (only `x < 6` is derived from `x < 5`)
#testOptimize [ "HypsNoNorm_12" ] (norm-result: 1) ∀ (x : Nat), x < 5 → 7 < x ===> ∀ (x : Nat), x < 5 → 7 < x

-- ∀ (x : Int), x < 5 → 7 < x ===> ∀ (x : Int), x < 5 → 7 < x
#testOptimize [ "HypsNoNorm_13" ] (norm-result: 1)
  ∀ (x : Int), x < 5 → 7 < x ===> ∀ (x : Int), x < Int.ofNat 5 → Int.ofNat 7 < x

-- ∀ (x : Nat), x < 5 ∧ 5 < x ===> ∀ (x : Nat), x < 5 ∧ 5 < x
-- the operands of a conjunction are not added to the hypothesis map
#testOptimize [ "HypsNoNorm_14" ] (norm-result: 1) ∀ (x : Nat), x < 5 ∧ 5 < x ===> ∀ (x : Nat), x < 5 ∧ 5 < x

end Test.OptimizeLTHyps
