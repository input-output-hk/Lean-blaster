import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Test.OptimizeLTInt

/-! ## Test objectives to validate the `Int` specific normalization rules on `LT.lt` (see `optimizeLT`):
      - 0 < -e ==> e < 0 (if Type(e) = Int)
      - Int.neg e1 < Int.neg e2 ==> e2 < e1
      - Int.ofNat e1 < Int.ofNat e2 ==> e1 < e2

    The rules trigger a restart so that the resulting `LT.lt` expression is normalized in turn.
-/

/-! Test cases for normalization rule `0 < -e ==> e < 0 (if Type(e) = Int)`. -/

-- ∀ (x : Int), 0 < -x ===> ∀ (x : Int), x < 0
#testOptimize [ "LTZeroNeg_1" ] (norm-result: 1) ∀ (x : Int), 0 < -x ===> ∀ (x : Int), x < Int.ofNat 0

-- ∀ (x y : Int), 0 < -(x * y) ===> ∀ (x y : Int), x * y < 0
#testOptimize [ "LTZeroNeg_2" ] (norm-result: 1)
  ∀ (x y : Int), 0 < -(x * y) ===> ∀ (x y : Int), Int.mul x y < Int.ofNat 0

-- ∀ (x : Int), 0 < -(3 + x) ===> ∀ (x : Int), x < -3
-- restart: `3 + x < 0` is reduced to `x < 0 - 3` (see rule `N1 + a < N2 ==> a < N2 "-" N1`)
#testOptimize [ "LTZeroNeg_3" ] (norm-result: 1) ∀ (x : Int), 0 < -(3 + x) ===> ∀ (x : Int), x < Int.negSucc 2

-- ∀ (x : Int), 0 < -(x + 1) ===> ∀ (x : Int), x < -1
#testOptimize [ "LTZeroNeg_4" ] (norm-result: 1) ∀ (x : Int), 0 < -(x + 1) ===> ∀ (x : Int), x < Int.negSucc 0

-- ∀ (x : Int), 0 < -(-x) ===> ∀ (x : Int), 0 < x
-- `-(-x)` is simplified to `x` beforehand (the rule is not applied)
#testOptimize [ "LTZeroNeg_5" ] (norm-result: 1) ∀ (x : Int), 0 < -(-x) ===> ∀ (x : Int), Int.ofNat 0 < x

-- (0 : Int) < -(-5) ===> True
-- `-(-5)` is folded to the literal `5` beforehand
#testOptimize [ "LTZeroNeg_6" ] (0 : Int) < -(-5) ===> True


/-! Test cases for normalization rule `-e < 0 ==> 0 < e (if Type(e) = Int)`. -/

-- ∀ (x : Int), -x < 0 ===> ∀ (x : Int), 0 < x
#testOptimize [ "LTNegZero_1" ] (norm-result: 1) ∀ (x : Int), -x < 0 ===> ∀ (x : Int), Int.ofNat 0 < x

-- ∀ (x y : Int), -(x * y) < 0 ===> ∀ (x y : Int), 0 < x * y
#testOptimize [ "LTNegZero_2" ] (norm-result: 1)
  ∀ (x y : Int), -(x * y) < 0 ===> ∀ (x y : Int), Int.ofNat 0 < Int.mul x y

-- ∀ (x : Int), -(3 + x) < 0 ===> ∀ (x : Int), -3 < x
-- restart: `0 < 3 + x` is reduced to `0 - 3 < x` (see rule `N1 < N2 + a ==> N1 "-" N2 < a`)
#testOptimize [ "LTNegZero_3" ] (norm-result: 1) ∀ (x : Int), -(3 + x) < 0 ===> ∀ (x : Int), Int.negSucc 2 < x

-- ∀ (x : Int), -(x + 1) < 0 ===> ∀ (x : Int), -1 < x
#testOptimize [ "LTNegZero_4" ] (norm-result: 1) ∀ (x : Int), -(x + 1) < 0 ===> ∀ (x : Int), Int.negSucc 0 < x

-- ∀ (x : Int), -(-x) < 0 ===> ∀ (x : Int), x < 0
-- `-(-x)` is simplified to `x` beforehand (the rule is not applied)
#testOptimize [ "LTNegZero_5" ] (norm-result: 1) ∀ (x : Int), -(-x) < 0 ===> ∀ (x : Int), x < Int.ofNat 0

-- (-(-5) : Int) < 0 ===> False
-- `-(-5)` is folded to the literal `5` beforehand
#testOptimize [ "LTNegZero_6" ] (-(-5) : Int) < 0 ===> False

-- ∀ (n : Nat), -(Int.ofNat n) < 0 ===> ∀ (n : Nat), 0 < n
-- restart: `Int.ofNat 0 < Int.ofNat n` is normalized to `0 < n` (see rule `Int.ofNat e1 < Int.ofNat e2 ==> e1 < e2`)
#testOptimize [ "LTNegZero_7" ] (norm-result: 1) ∀ (n : Nat), -(Int.ofNat n) < 0 ===> ∀ (n : Nat), 0 < n

-- ∀ (x : Int), (-x < 0) = (0 < x) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "LTNegZero_8" ] ∀ (x : Int), (-x < 0) = (0 < x) ===> True

-- ∀ (x : Int), -x < 0 → 0 < x ===> True
#testOptimize [ "LTNegZero_9" ] ∀ (x : Int), -x < 0 → 0 < x ===> True


/-! Test cases for simplification rules on a negated operand compared with a literal:
      - N < Int.neg (Int.ofNat e) ==> False (if N ≥ 0)
      - N < Int.neg e ==> e < "(Int.neg N)" (if N < 0)
      - Int.neg (Int.ofNat e) < N ==> True (if N > 0)
      - Int.neg e < N ==> "(Int.neg N)" < e (if N < 0)
-/

-- ∀ (n : Nat), 3 < -(Int.ofNat n) ===> False
#testOptimize [ "LTNegCst_1" ] ∀ (n : Nat), 3 < -(Int.ofNat n) ===> False

-- ∀ (n : Nat), 0 < -(Int.ofNat n) ===> False
-- `0 < -e ==> e < 0` is applied first, and `Int.ofNat n < 0` is simplified to `False`
#testOptimize [ "LTNegCst_2" ] ∀ (n : Nat), 0 < -(Int.ofNat n) ===> False

-- ∀ (n : Nat), -(Int.ofNat n) < 3 ===> True
#testOptimize [ "LTNegCst_3" ] ∀ (n : Nat), -(Int.ofNat n) < 3 ===> True

-- ∀ (n : Nat), -(Int.ofNat n) < 1 ===> True
#testOptimize [ "LTNegCst_4" ] ∀ (n : Nat), -(Int.ofNat n) < 1 ===> True

-- ∀ (n : Nat), -(Int.ofNat (n + 1)) < 3 ===> True
#testOptimize [ "LTNegCst_5" ] ∀ (n : Nat), -(Int.ofNat (n + 1)) < 3 ===> True

-- ∀ (x : Int), -3 < -x ===> ∀ (x : Int), x < 3
#testOptimize [ "LTNegCst_6" ] (norm-result: 1) ∀ (x : Int), -3 < -x ===> ∀ (x : Int), x < Int.ofNat 3

-- ∀ (x : Int), -x < -3 ===> ∀ (x : Int), 3 < x
#testOptimize [ "LTNegCst_7" ] (norm-result: 1) ∀ (x : Int), -x < -3 ===> ∀ (x : Int), Int.ofNat 3 < x

-- ∀ (x : Int), -1 < -x ===> ∀ (x : Int), x < 1
#testOptimize [ "LTNegCst_8" ] (norm-result: 1) ∀ (x : Int), -1 < -x ===> ∀ (x : Int), x < Int.ofNat 1

-- ∀ (x : Int), -x < -1 ===> ∀ (x : Int), 1 < x
#testOptimize [ "LTNegCst_9" ] (norm-result: 1) ∀ (x : Int), -x < -1 ===> ∀ (x : Int), Int.ofNat 1 < x

-- ∀ (x y : Int), -(x * y) < -3 ===> ∀ (x y : Int), 3 < x * y
#testOptimize [ "LTNegCst_10" ] (norm-result: 1)
  ∀ (x y : Int), -(x * y) < -3 ===> ∀ (x y : Int), Int.ofNat 3 < Int.mul x y

-- ∀ (x : Int), (-3 < -x) = (x < 3) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "LTNegCst_11" ] ∀ (x : Int), (-3 < -x) = (x < 3) ===> True

-- ∀ (x : Int), -3 < -x → x < 3 ===> True
#testOptimize [ "LTNegCst_12" ] ∀ (x : Int), -3 < -x → x < 3 ===> True

-- ∀ (x : Int), x < 3 → -3 < -x ===> True
#testOptimize [ "LTNegCst_13" ] ∀ (x : Int), x < 3 → -3 < -x ===> True

-- ∀ (n : Nat), 3 < -(Int.ofNat n) → n = 0 ===> True
-- the hypothesis is `False`
#testOptimize [ "LTNegCst_14" ] ∀ (n : Nat), 3 < -(Int.ofNat n) → n = 0 ===> True

-- ∀ (x : Int), 3 < -(Int.ofNat 2) ===> False
-- `-(Int.ofNat 2)` is folded to the literal `-2` beforehand
#testOptimize [ "LTNegCst_15" ] (3 : Int) < -(Int.ofNat 2) ===> False


/-! Test cases for the rules on a negated operand compared with a literal requiring a restart. -/

-- ∀ (x : Int), -3 < -(x + 1) ===> ∀ (x : Int), x < 2
-- restart: `x + 1 < 3` is reduced to `x < 3 - 1` (see rule `N1 + a < N2 ==> a < N2 "-" N1`)
#testOptimize [ "LTNegCstRestart_1" ] (norm-result: 1) ∀ (x : Int), -3 < -(x + 1) ===> ∀ (x : Int), x < Int.ofNat 2

-- ∀ (x : Int), -(x + 1) < -3 ===> ∀ (x : Int), 2 < x
#testOptimize [ "LTNegCstRestart_2" ] (norm-result: 1) ∀ (x : Int), -(x + 1) < -3 ===> ∀ (x : Int), Int.ofNat 2 < x

-- ∀ (x : Int), -5 < -(3 + x) ===> ∀ (x : Int), x < 2
#testOptimize [ "LTNegCstRestart_3" ] (norm-result: 1) ∀ (x : Int), -5 < -(3 + x) ===> ∀ (x : Int), x < Int.ofNat 2

-- ∀ (x : Int), -(3 + x) < -5 ===> ∀ (x : Int), 2 < x
#testOptimize [ "LTNegCstRestart_4" ] (norm-result: 1) ∀ (x : Int), -(3 + x) < -5 ===> ∀ (x : Int), Int.ofNat 2 < x

-- ∀ (n : Nat), -3 < -(Int.ofNat n) ===> ∀ (n : Nat), n < 3
-- restart: `Int.ofNat n < Int.ofNat 3` is normalized to `n < 3`
#testOptimize [ "LTNegCstRestart_5" ] (norm-result: 1) ∀ (n : Nat), -3 < -(Int.ofNat n) ===> ∀ (n : Nat), n < 3

-- ∀ (n : Nat), -(Int.ofNat n) < -3 ===> ∀ (n : Nat), 3 < n
#testOptimize [ "LTNegCstRestart_6" ] (norm-result: 1) ∀ (n : Nat), -(Int.ofNat n) < -3 ===> ∀ (n : Nat), 3 < n

-- ∀ (n : Nat), -(Int.ofNat n) < -(Int.ofNat 3) ===> ∀ (n : Nat), 3 < n
-- `Int.neg e1 < Int.neg e2 ==> e2 < e1` is applied first
#testOptimize [ "LTNegCstRestart_7" ] (norm-result: 1)
  ∀ (n : Nat), -(Int.ofNat n) < -(Int.ofNat 3) ===> ∀ (n : Nat), 3 < n

-- ∀ (x : Int), -3 < -(-x) ===> ∀ (x : Int), -3 < x
-- `-(-x)` is simplified to `x` beforehand (the rule is not applied)
#testOptimize [ "LTNegCstRestart_8" ] (norm-result: 1) ∀ (x : Int), -3 < -(-x) ===> ∀ (x : Int), Int.negSucc 2 < x


/-! Test cases for normalization rule `Int.neg e1 < Int.neg e2 ==> e2 < e1`. -/

-- ∀ (x y : Int), -x < -y ===> ∀ (x y : Int), y < x
#testOptimize [ "LTNegNeg_1" ] ∀ (x y : Int), -x < -y ===> ∀ (x y : Int), y < x

-- ∀ (x : Int), -x < -(x + 1) ===> False
-- restart: `1 + x < x` is simplified to `False` (see rule `N + e < e ==> False (if N > 0)`)
#testOptimize [ "LTNegNeg_2" ] ∀ (x : Int), -x < -(x + 1) ===> False

-- ∀ (x : Int), -(x + 1) < -x ===> True
-- restart: `x < 1 + x` is simplified to `True` (see rule `e < N + e ==> True (if N > 0)`)
#testOptimize [ "LTNegNeg_3" ] ∀ (x : Int), -(x + 1) < -x ===> True

-- ∀ (x y : Int), -(x + y) < -x ===> ∀ (x y : Int), x < x + y
#testOptimize [ "LTNegNeg_4" ] ∀ (x y : Int), -(x + y) < -x ===> ∀ (x y : Int), x < Int.add x y

-- ∀ (x y : Int), (-x < -y) = (y < x) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "LTNegNeg_5" ] ∀ (x y : Int), (-x < -y) = (y < x) ===> True


/-! Test cases for normalization rule `Int.ofNat e1 < Int.ofNat e2 ==> e1 < e2`. -/

-- ∀ (x y : Nat), Int.ofNat x < Int.ofNat y ===> ∀ (x y : Nat), x < y
#testOptimize [ "LTOfNat_1" ] ∀ (x y : Nat), Int.ofNat x < Int.ofNat y ===> ∀ (x y : Nat), x < y

-- ∀ (x y : Nat), Int.ofNat (x + y) < Int.ofNat x ===> False
-- restart: `x + y < x` is simplified to `False` on `Nat` (see rule `a + b < a ==> False`)
#testOptimize [ "LTOfNat_2" ] ∀ (x y : Nat), Int.ofNat (x + y) < Int.ofNat x ===> False

-- ∀ (x : Nat), Int.ofNat x < Int.ofNat (x + 3) ===> True
-- restart: `x < 3 + x` is simplified to `True` on `Nat`
#testOptimize [ "LTOfNat_3" ] ∀ (x : Nat), Int.ofNat x < Int.ofNat (x + 3) ===> True

-- ∀ (x : Nat), Int.ofNat x < Int.ofNat 1 ===> ∀ (x : Nat), 0 = x
-- restart: `x < 1` is normalized to `0 = x` on `Nat`
#testOptimize [ "LTOfNat_4" ] (norm-result: 1) ∀ (x : Nat), Int.ofNat x < Int.ofNat 1 ===> ∀ (x : Nat), 0 = x

-- ∀ (x y : Nat), (Int.ofNat x < Int.ofNat y) = (x < y) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "LTOfNat_5" ] ∀ (x y : Nat), (Int.ofNat x < Int.ofNat y) = (x < y) ===> True


/-! Test cases to ensure that the `Int` normalization rules are not wrongly applied. -/

-- ∀ (x : Int), 1 < -x ===> ∀ (x : Int), 1 < -x
-- rule `0 < -e ==> e < 0` requires the left operand to be `0`, and rule
-- `N < Int.neg e ==> e < "(Int.neg N)"` requires `N < 0`
#testOptimize [ "LTIntNoNorm_1" ] (norm-result: 1) ∀ (x : Int), 1 < -x ===> ∀ (x : Int), Int.ofNat 1 < Int.neg x

-- ∀ (x : Int), 0 < x ===> ∀ (x : Int), 0 < x
#testOptimize [ "LTIntNoNorm_2" ] (norm-result: 1) ∀ (x : Int), 0 < x ===> ∀ (x : Int), Int.ofNat 0 < x

-- ∀ (x : Int), -x < 1 ===> ∀ (x : Int), -x < 1
-- rule `-e < 0 ==> 0 < e` requires the right operand to be `0`, and rule
-- `Int.neg e < N ==> "(Int.neg N)" < e` requires `N < 0`
#testOptimize [ "LTIntNoNorm_3" ] (norm-result: 1) ∀ (x : Int), -x < 1 ===> ∀ (x : Int), Int.neg x < Int.ofNat 1

-- ∀ (x y : Int), -x < y ===> ∀ (x y : Int), -x < y
-- rule `Int.neg e1 < Int.neg e2 ==> e2 < e1` requires both operands to be negations
#testOptimize [ "LTIntNoNorm_4" ] ∀ (x y : Int), -x < y ===> ∀ (x y : Int), Int.neg x < y

-- ∀ (x y : Int), x < -y ===> ∀ (x y : Int), x < -y
#testOptimize [ "LTIntNoNorm_5" ] ∀ (x y : Int), x < -y ===> ∀ (x y : Int), x < Int.neg y

-- ∀ (x : Nat) (y : Int), Int.ofNat x < y ===> ∀ (x : Nat) (y : Int), Int.ofNat x < y
-- rule `Int.ofNat e1 < Int.ofNat e2 ==> e1 < e2` requires both operands to be `Int.ofNat` applications
#testOptimize [ "LTIntNoNorm_6" ] ∀ (x : Nat) (y : Int), Int.ofNat x < y ===> ∀ (x : Nat) (y : Int), Int.ofNat x < y

-- ∀ (x : Nat) (y : Int), y < Int.ofNat x ===> ∀ (x : Nat) (y : Int), y < Int.ofNat x
#testOptimize [ "LTIntNoNorm_7" ] ∀ (x : Nat) (y : Int), y < Int.ofNat x ===> ∀ (x : Nat) (y : Int), y < Int.ofNat x

-- ∀ (n : Nat), 3 < -(Int.ofNat n + 1) ===> ∀ (n : Nat), 3 < -(1 + Int.ofNat n)
-- rule `N < Int.neg (Int.ofNat e) ==> False` requires the negated operand to be an `Int.ofNat` application
#testOptimize [ "LTIntNoNorm_8" ] (norm-result: 1)
  ∀ (n : Nat), 3 < -(Int.ofNat n + 1) ===> ∀ (n : Nat), Int.ofNat 3 < Int.neg (Int.add (Int.ofNat 1) (Int.ofNat n))

-- ∀ (x : Int), -x < 3 ===> ∀ (x : Int), -x < 3
-- rule `Int.neg (Int.ofNat e) < N ==> True` requires the negated operand to be an `Int.ofNat` application
#testOptimize [ "LTIntNoNorm_9" ] (norm-result: 1) ∀ (x : Int), -x < 3 ===> ∀ (x : Int), Int.neg x < Int.ofNat 3

-- ∀ (x y : Int), -x < -y ===> ∀ (x y : Int), y < x
-- the literal rules do not apply when both operands are negations of non-literals
#testOptimize [ "LTIntNoNorm_10" ] ∀ (x y : Int), -x < -y ===> ∀ (x y : Int), y < x

end Test.OptimizeLTInt
