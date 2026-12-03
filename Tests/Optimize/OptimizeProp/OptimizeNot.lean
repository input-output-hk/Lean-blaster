import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Tests.OptimizeNot
/-! ## Test objectives to validate normalization and simplification rules on ``Not -/

/-! Test cases for simplification rule `¬ False ==> True`. -/

-- ¬ False ===> True
#testOptimize [ "NotFalse_1" ] ¬ False ===> True

-- ¬ (true = false) ===> True
#testOptimize [ "NotFalse_2" ] ¬ (true = false) ===> True

-- ¬ ((10 : Nat) = 20) ===> True
#testOptimize [ "NotFalse_3" ] ¬ ((10 : Nat) = 20) ===> True

-- ¬ (¬ True) ===> True
#testOptimize [ "NotFalse_4" ] ¬ (¬ True) ===> True

-- ¬ (¬ a ∧ b) ===> True
#testOptimize [ "NotFalse_5" ] ∀ (a : Prop), ¬ (¬ a ∧ a) ===> True

-- ¬ (Nat.ble (10 : Nat) 0) ===> True
#testOptimize [ "NotFalse_6" ] ¬ (Nat.ble (10 : Nat) 0) ===> True

-- ¬ ((a ∨ (b ∧ ¬ b)) ∧ ¬ a) ==> True
#testOptimize [ "NotFalse_7" ] ∀ (a b : Prop), ¬ ((a ∨ (b ∧ ¬ b)) ∧ ¬ a) ===> True


/-! Test cases for simplification rule `¬ True ==> False`. -/

-- ¬ True ===> False
#testOptimize [ "NotTrue_1" ] ¬ True ===> False

-- ¬ (true = true) ===> False
#testOptimize [ "NotTrue_2" ] ¬ (true = true) ===> False

-- ¬ ((10 : Nat) = 10) ===> False
#testOptimize [ "NotTrue_3" ] ¬ ((10 : Nat) = 10) ===> False

-- ¬ (¬ False) ===> False
#testOptimize [ "NotTrue_4" ] ¬ (¬ False) ===> False

-- ¬ (¬ a ∨ a) ===> False
#testOptimize [ "NotTrue_5" ] ∀ (a : Prop), ¬ (¬ a ∨ a) ===> False

-- ¬ (Nat.blt Nat.zero 10) ===> False
#testOptimize [ "NotTrue_6" ] ¬ (Nat.blt Nat.zero 10) ===> False

-- ¬ ((a ∨ (b ∧ ¬ b)) ∨ ¬ a) ==> False
#testOptimize [ "NotTrue_7" ] ∀ (a b : Prop), ¬ ((a ∨ (b ∧ ¬ b)) ∨ ¬ a) ===> False


/-! Test cases for simplification rule `¬ (¬ e) ==> e`. -/

-- ¬ (¬ a) ===> a
#testOptimize [ "Not_1" ] ∀ (a : Prop), ¬ (¬ a) ===> ∀ (a : Prop), a

-- ¬ (¬ a) = a ===> True
#testOptimize [ "Not_2" ] ∀ (a : Prop), ¬ (¬ a) = a ===> True

-- ¬ (¬ (¬ a)) ===> ¬ a
#testOptimize [ "Not_3" ] ∀ (a : Prop), ¬ (¬ (¬ a)) ===> ∀ (a : Prop), ¬ a

-- ¬ (¬ (¬ (¬ a))) ===> a
#testOptimize [ "Not_4" ] ∀ (a : Prop), ¬ (¬ (¬ (¬ a))) ===> ∀ (a : Prop), a

-- ¬ (¬ (a ∧ b)) ===> a ∧ b
#testOptimize [ "Not_5" ] ∀ (a b : Prop), ¬ (¬ (a ∧ b)) ===> ∀ (a b : Prop), a ∧ b

-- ¬ (¬ (a = b)) ===> a = b
#testOptimize [ "Not_6" ] ∀ (a b : Prop), ¬ (¬ (a = b)) ===> ∀ (a b : Prop), a = b

-- ¬ (false = a) ===> a (with Type(a) = Prop)
-- NOTE: `false = a` is interpreted as `(false = true) = a`, which is in turn reduced to
--       `False = a` and then to `¬ a`.
#testOptimize [ "Not_7" ]  ∀ (a : Prop), ¬ (false = a) ===> ∀ (a : Prop), a


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
     - `¬ False ==> True`
     - `¬ True ==> False`
     - `¬ (¬ e) ==> e`
-/

-- ¬ a ===> ¬ a
#testOptimize [ "NotUnchanged_1" ] ∀ (a : Prop), ¬ a ===> ∀ (a : Prop), ¬ a

-- ¬ (a ∧ b) ===> ¬ (a ∧ b)
#testOptimize [ "NotUnchanged_2" ] ∀ (a b : Prop), ¬ (a ∧ b) ===> ∀ (a b : Prop), ¬ (a ∧ b)

-- ¬ (a ∨ b) ===> ¬ (a ∨ b)
#testOptimize [ "NotUnchanged_3" ] ∀ (a b : Prop), ¬ (a ∨ b) ===> ∀ (a b : Prop), ¬ (a ∨ b)

-- ¬ (a → b) ===> ¬ (a → b)
#testOptimize [ "NotUnchanged_4" ] ∀ (a b : Prop), ¬ (a → b) ===> ∀ (a b : Prop), ¬ (a → b)

-- ¬ (if c then a else b) ===> ¬ (Blaster.dite' (true = c) (λ _ => a) (λ _ => b))
#testOptimize [ "NotUnchanged_5" ]
  ∀ (c : Bool) (a b : Prop), ¬ (if c then a else b) ===>
  ∀ (c : Bool) (a b : Prop), ¬ (Blaster.dite' (true = c) (λ _ => a) (λ _ => b))

-- ¬ ((¬ a) ∧ b) ===> ¬ ((¬ a) ∧ b)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "NotUnchanged_6" ] ∀ (a b : Prop), ¬ ((¬ a) ∧ b) ===> ∀ (a b : Prop), ¬ (b ∧ ¬ a)

-- ¬ ((¬ a) = b) ===> ¬ ((¬ a) = b)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "NotUnchanged_7" ] ∀ (a b : Prop), ¬ ((¬ a) = b) ===> ∀ (a b : Prop), ¬ (b = ¬ a)


/-! Test cases for simplification rule `¬ (false = e) ==> true = e`. -/

-- ¬ (false = a) ===> true = a (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_1" ] ∀ (a : Bool), ¬ (false = a) ===> ∀ (a : Bool), true = a

-- (¬ (false = a)) = (true = a) ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_2" ] ∀ (a : Bool), (¬ (false = a)) = (true = a) ===> True

-- ¬ (a = false) ===> true = a (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_3" ] ∀ (a : Bool), ¬ (a = false) ===> ∀ (a : Bool), true = a

-- (¬ (false = a)) = a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_4" ] ∀ (a : Bool), (¬ (false = a)) = a ===> True

-- ¬ (a = false) = a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_5" ] ∀ (a : Bool), (¬ (a = false)) = a ===> True

-- ¬ (a = (b && ! b)) ===> true = a (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_6" ] ∀ (a b : Bool), ¬ (a = (b && !b)) ===> ∀ (a : Bool), true = a

-- ¬ (a = (b && ! b)) = a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_7" ] ∀ (a b : Bool), (¬ (a = (b && !b))) = a ===> True

-- ¬ (!a) ===> true = a (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_8" ] ∀ (a : Bool), (¬ !a) ===> ∀ (a : Bool), true = a

-- let x := a || a in
-- let y := ! a || ! x in
-- ¬ y ===> true = a (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_9" ] ∀ (a : Bool), let x := a || a; let y := !a || !x; ¬ y ===> ∀ (a : Bool), true = a

-- let x := a || a in
-- let y := ! a || ! x in
-- (¬ y) = a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_10" ] ∀ (a : Bool), let x := a || a; let y := !a || !x; (¬ y) = a ===> True


/-! Test cases for simplification rule `¬ (true = e) ==> false = e`. -/

-- ¬ (true = a) ===> false = a (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_1" ] ∀ (a : Bool), ¬ (true = a) ===> ∀ (a : Bool), false = a

-- (¬ (true = a)) = (false = a) ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_2" ] ∀ (a : Bool), (¬ (true = a)) = (false = a) ===> True

-- ¬ (a = true) ===> false = a (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_3" ] ∀ (a : Bool), ¬ (a = true) ===> ∀ (a : Bool), false = a

-- ¬ (true = a) = not a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_4" ] ∀ (a : Bool), (¬ (true = a)) = not a ===> True

-- ¬ (a = false) = not a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_5" ] ∀ (a : Bool), (¬ (a = true)) = not a ===> True

-- ¬ (a = (b || ! b)) ===> false = a (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_6" ] ∀ (a b : Bool), ¬ (a = (b || !b)) ===> ∀ (a : Bool), false = a

-- ¬ (a = (b || ! b)) = not a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_7" ] ∀ (a b : Bool), (¬ (a = (b || !b))) = not a ===> True

-- ¬ a ===> false = a  (with Type(a) = Bool)
#testOptimize [ "NotEqFalse_8" ] ∀ (a : Bool), ¬ a ===> ∀ (a : Bool), false = a

-- let x := a && a in
-- let y := a || x in
-- ¬ y ===> false = a (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_9" ] ∀ (a : Bool), let x := a && a; let y := a || x; ¬ y ===> ∀ (a : Bool), false = a

-- let x := a && a in
-- let y := a || x in
-- (¬ y) = not a ===> True (with Type(a) = Bool)
#testOptimize [ "NotEqTrue_10" ] ∀ (a : Bool), let x := a && a; let y := a || x; (¬ y) = not a ===> True


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
     - `¬ (false = e) ==> true = e`
     - `¬ (true = e) ==> false = e`
-/

-- ¬ (a = b) ===> ¬ (a = b) (with Type(a) = Type(b) = Bool)
#testOptimize [ "NotEqBoolCstUnchanged_1" ] ∀ (a b : Bool), ¬ (a = b) ===> ∀ (a b : Bool), ¬ (a = b)

-- ¬ ((!a) = b) ===> ¬ ((!a) = b) (with Type(a) = Type(b) = Bool)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "NotEqBoolCstUnchanged_2" ] ∀ (a b : Bool), ¬ ((!a) = b) ===> ∀ (a b : Bool), ¬ (b = !a)


/-! Test cases for normalization rule `¬ (0 < e) ==> 0 = e` (with Type(e) = Nat). -/

-- ¬ (0 < n) ===> 0 = n
#testOptimize [ "NotZeroLt_1" ] (norm-result: 1) ∀ (n : Nat), ¬ (0 < n) ===> ∀ (n : Nat), 0 = n

-- ¬ (n > 0) ===> 0 = n
#testOptimize [ "NotZeroLt_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (n > 0) ===> ∀ (n : Nat), 0 = n

-- ¬ (0 < n + m) ===> 0 = Nat.add n m
#testOptimize [ "NotZeroLt_3" ] (norm-result: 1) ∀ (n m : Nat), ¬ (0 < n + m) ===> ∀ (n m : Nat), 0 = Nat.add n m

-- (¬ (0 < n)) = (0 = n) ===> True
#testOptimize [ "NotZeroLt_4" ] ∀ (n : Nat), (¬ (0 < n)) = (0 = n) ===> True

-- ¬ (0 < n) → n = 0 ===> True
-- NOTE: the normalized hypothesis `0 = n` rewrites `n` to `0` in the conclusion
#testOptimize [ "NotZeroLt_5" ] ∀ (n : Nat), ¬ (0 < n) → n = 0 ===> True

-- ¬ (0 < n) → n + m = m ===> True
#testOptimize [ "NotZeroLt_6" ] ∀ (n m : Nat), ¬ (0 < n) → n + m = m ===> True

-- ¬ (0 < 5) ===> False
#testOptimize [ "NotZeroLt_7" ] ¬ ((0 : Nat) < 5) ===> False

-- ¬ (0 < 0) ===> True
#testOptimize [ "NotZeroLt_8" ] ¬ ((0 : Nat) < 0) ===> True

-- let x := n + 1; ¬ (0 < x) ===> False
#testOptimize [ "NotZeroLt_9" ] ∀ (n : Nat), let x := n + 1; ¬ (0 < x) ===> False

-- ¬ (¬ (0 < n)) ===> 0 < n
#testOptimize [ "NotZeroLt_10" ] (norm-result: 1) ∀ (n : Nat), ¬ (¬ (0 < n)) ===> ∀ (n : Nat), 0 < n


/-! Test cases for normalization rule `¬ (0 = e) ==> 0 < e` (with Type(e) = Nat). -/

-- ¬ (0 = n) ===> 0 < n
#testOptimize [ "NotZeroEq_1" ] (norm-result: 1) ∀ (n : Nat), ¬ (0 = n) ===> ∀ (n : Nat), 0 < n

-- ¬ (n = 0) ===> 0 < n
-- NOTE: reordering applied on commutative operators
#testOptimize [ "NotZeroEq_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (n = 0) ===> ∀ (n : Nat), 0 < n

-- n ≠ 0 ===> 0 < n
#testOptimize [ "NotZeroEq_3" ] (norm-result: 1) ∀ (n : Nat), n ≠ 0 ===> ∀ (n : Nat), 0 < n

-- ¬ (n + m = 0) ===> 0 < Nat.add n m
#testOptimize [ "NotZeroEq_4" ] (norm-result: 1) ∀ (n m : Nat), ¬ (n + m = 0) ===> ∀ (n m : Nat), 0 < Nat.add n m

-- (¬ (0 = n)) = (0 < n) ===> True
#testOptimize [ "NotZeroEq_5" ] ∀ (n : Nat), (¬ (0 = n)) = (0 < n) ===> True

-- ¬ (0 = n) → 0 < n ===> True
#testOptimize [ "NotZeroEq_6" ] ∀ (n : Nat), ¬ (0 = n) → 0 < n ===> True

-- ¬ (0 = n) → ¬ (0 < n) ===> 0 = n
-- NOTE: the normalized hypothesis `0 < n` reduces the conclusion to `False`,
--       and `0 < n → False` is then normalized to `¬ (0 < n)` and finally to `0 = n`.
#testOptimize [ "NotZeroEq_7" ] (norm-result: 1) ∀ (n : Nat), ¬ (0 = n) → ¬ (0 < n) ===> ∀ (n : Nat), 0 = n

-- ¬ (0 = n) → n = 0 ===> 0 = n
#testOptimize [ "NotZeroEq_8" ] (norm-result: 1) ∀ (n : Nat), ¬ (0 = n) → n = 0 ===> ∀ (n : Nat), 0 = n

-- ¬ (0 = 5) ===> True
#testOptimize [ "NotZeroEq_9" ] ¬ ((0 : Nat) = 5) ===> True

-- ¬ (0 = 0) ===> False
#testOptimize [ "NotZeroEq_10" ] ¬ ((0 : Nat) = 0) ===> False


/-! Test cases to ensure that the following normalization rules are not applied wrongly:
     - `¬ (0 < e) ==> 0 = e` (with Type(e) = Nat)
     - `¬ (0 = e) ==> 0 < e` (with Type(e) = Nat)
-/

-- ¬ (1 < n) ===> n < 2
#testOptimize [ "NotZeroNatUnchanged_1" ] (norm-result: 1) ∀ (n : Nat), ¬ (1 < n) ===> ∀ (n : Nat), n < 2

-- ¬ (m < n) ===> ¬ (m < n)
#testOptimize [ "NotZeroNatUnchanged_2" ] ∀ (n m : Nat), ¬ (m < n) ===> ∀ (n m : Nat), ¬ (m < n)

-- ¬ (1 = n) ===> ¬ (1 = n)
#testOptimize [ "NotZeroNatUnchanged_3" ] (norm-result: 1) ∀ (n : Nat), ¬ (1 = n) ===> ∀ (n : Nat), ¬ (1 = n)

-- ¬ (n = m) ===> ¬ (n = m)
#testOptimize [ "NotZeroNatUnchanged_4" ] ∀ (n m : Nat), ¬ (n = m) ===> ∀ (n m : Nat), ¬ (n = m)

-- ¬ (0 < i) ===> i < 1 (with Type(i) = Int)
#testOptimize [ "NotZeroIntUnchanged_5" ] (norm-result: 1) ∀ (i : Int), ¬ (0 < i) ===> ∀ (i : Int), i < 1

#testOptimize [ "NotZeroIntUnchanged_6" ] (norm-result: 1) ∀ (i : Int), ¬ (0 = i) ===> ∀ (i : Int), ¬ (0 = i)


/-! Test cases for simplification rules:
     - `¬ (¬ e1 ∧ ¬ e2) ==> e1 ∨ e2`
     - `¬ (¬ e1 ∨ ¬ e2) ==> e1 ∧ e2`
-/

-- ¬ (¬ a ∧ ¬ b) ===> a ∨ b
#testOptimize [ "NotDeMorgan_1" ] ∀ (a b : Prop), ¬ (¬ a ∧ ¬ b) ===> ∀ (a b : Prop), a ∨ b

-- ¬ (¬ a ∨ ¬ b) ===> a ∧ b
#testOptimize [ "NotDeMorgan_2" ] ∀ (a b : Prop), ¬ (¬ a ∨ ¬ b) ===> ∀ (a b : Prop), a ∧ b

-- (¬ (¬ a ∧ ¬ b)) = (a ∨ b) ===> True
#testOptimize [ "NotDeMorgan_3" ] ∀ (a b : Prop), (¬ (¬ a ∧ ¬ b)) = (a ∨ b) ===> True

-- (¬ (¬ a ∨ ¬ b)) = (a ∧ b) ===> True
#testOptimize [ "NotDeMorgan_4" ] ∀ (a b : Prop), (¬ (¬ a ∨ ¬ b)) = (a ∧ b) ===> True

-- ¬ (¬ a ∧ ¬ a) ===> a
#testOptimize [ "NotDeMorgan_5" ] ∀ (a : Prop), ¬ (¬ a ∧ ¬ a) ===> ∀ (a : Prop), a

-- ¬ (¬ a ∨ ¬ a) ===> a
#testOptimize [ "NotDeMorgan_6" ] ∀ (a : Prop), ¬ (¬ a ∨ ¬ a) ===> ∀ (a : Prop), a

-- ¬ (¬ (a ∨ b) ∧ ¬ c) ===> c ∨ a ∨ b
-- NOTE: reordering applied on commutative operators
#testOptimize [ "NotDeMorgan_7" ] ∀ (a b c : Prop), ¬ (¬ (a ∨ b) ∧ ¬ c) ===> ∀ (a b c : Prop), c ∨ a ∨ b

-- ¬ (¬ (¬ a ∧ ¬ b)) ===> ¬ (a ∨ b)
#testOptimize [ "NotDeMorgan_8" ] ∀ (a b : Prop), ¬ (¬ (¬ a ∧ ¬ b)) ===> ∀ (a b : Prop), ¬ (a ∨ b)

-- ¬ (¬ a ∧ ¬ b) → a ∨ b ===> True
#testOptimize [ "NotDeMorgan_9" ] ∀ (a b : Prop), ¬ (¬ a ∧ ¬ b) → a ∨ b ===> True

-- ¬ (¬ a ∨ ¬ b) → a ===> True
#testOptimize [ "NotDeMorgan_10" ] ∀ (a b : Prop), ¬ (¬ a ∨ ¬ b) → a ===> True

-- let x := ¬ a; let y := ¬ b; ¬ (x ∧ y) ===> a ∨ b
#testOptimize [ "NotDeMorgan_11" ] ∀ (a b : Prop), let x := ¬ a; let y := ¬ b; ¬ (x ∧ y) ===> ∀ (a b : Prop), a ∨ b

-- ¬ (¬ a ∧ ¬ b) ===> true = (a || b) (with Type(a) = Type(b) = Bool)
#testOptimize [ "NotDeMorgan_12" ] ∀ (a b : Bool), ¬ (¬ a ∧ ¬ b) ===> ∀ (a b : Bool), true = (a || b)

-- ¬ (¬ a ∨ ¬ b) ===> true = (a && b) (with Type(a) = Type(b) = Bool)
#testOptimize [ "NotDeMorgan_13" ] ∀ (a b : Bool), ¬ (¬ a ∨ ¬ b) ===> ∀ (a b : Bool), true = (a && b)

-- ¬ (¬ (a < n) ∧ ¬ (a < m)) ===> a < n ∨ a < m
#testOptimize [ "NotDeMorgan_14" ] (norm-result: 1)
  ∀ (a n m : Nat), ¬ (¬ (a < n) ∧ ¬ (a < m)) ===> ∀ (a n m : Nat), a < n ∨ a < m


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
     - `¬ (¬ e1 ∧ ¬ e2) ==> e1 ∨ e2`
     - `¬ (¬ e1 ∨ ¬ e2) ==> e1 ∧ e2`
-/

-- ¬ (a ∨ ¬ b) ===> ¬ (a ∨ ¬ b)
#testOptimize [ "NotDeMorganUnchanged_1" ] ∀ (a b : Prop), ¬ (a ∨ ¬ b) ===> ∀ (a b : Prop), ¬ (a ∨ ¬ b)

-- ¬ (¬ a → ¬ b) ===> ¬ (¬ a → ¬ b)
#testOptimize [ "NotDeMorganUnchanged_2" ] ∀ (a b : Prop), ¬ (¬ a → ¬ b) ===> ∀ (a b : Prop), ¬ (¬ a → ¬ b)

-- ¬ (¬ a ∧ ¬ b ∧ ¬ c) ===> ¬ (¬ a ∧ ¬ b ∧ ¬ c)
-- NOTE: the rule only applies when both operands are negations (`¬ b ∧ ¬ c` is not)
-- NOTE: test case can be reduced to `a ∨ b ∨ c` by extending the de-morgan rule
#testOptimize [ "NotDeMorganUnchanged_3" ]
  ∀ (a b c : Prop), ¬ (¬ a ∧ ¬ b ∧ ¬ c) ===> ∀ (a b c : Prop), ¬ (¬ a ∧ ¬ b ∧ ¬ c)

-- ¬ (¬ (0 < n) ∨ ¬ (0 < m)) ===> ¬ (0 = n ∨ 0 = m)
-- NOTE: `¬ (0 < e) ==> 0 = e` is applied on the operands first, hence the operands are no longer negations
#testOptimize [ "NotDeMorganUnchanged_4" ] (norm-result: 1)
  ∀ (n m : Nat), ¬ (¬ (0 < n) ∨ ¬ (0 < m)) ===> ∀ (n m : Nat), ¬ (0 = n ∨ 0 = m)

--  ∀ (n m : Nat), ¬ (¬ (1 < n) ∧ ¬ (1 < m)) ===> ∀ (n m : Nat), ¬ (n < 2 ∧ m < 2)
#testOptimize [ "NotDeMorganUnchanged_5" ] (norm-result: 1)
  ∀ (n m : Nat), ¬ (¬ (1 < n) ∧ ¬ (1 < m)) ===> ∀ (n m : Nat), ¬ (n < 2 ∧ m < 2)


/-! Test cases for normalization rule `¬ (e < N) ==> "N - 1" < e` (with Type(e) = Nat ∧ N ≠ 0). -/

-- ¬ (n < 5) ===> 4 < n
#testOptimize [ "NotLtNatCst_1" ] (norm-result: 1) ∀ (n : Nat), ¬ (n < 5) ===> ∀ (n : Nat), 4 < n

-- ¬ (n < 1) ===> 0 < n
-- NOTE: `n < 1` is normalized to `0 = n` beforehand, and `¬ (0 = n) ==> 0 < n`
#testOptimize [ "NotLtNatCst_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (n < 1) ===> ∀ (n : Nat), 0 < n

-- ¬ (f n < 5) ===> 4 < f n
#testOptimize [ "NotLtNatCst_3" ] (norm-result: 1)
  ∀ (n : Nat) (f : Nat → Nat), ¬ (f n < 5) ===> ∀ (n : Nat) (f : Nat → Nat), 4 < f n

-- ¬ (xs.length < 5) ===> 4 < xs.length
#testOptimize [ "NotLtNatCst_4" ] (norm-result: 1)
  ∀ (xs : List Nat), ¬ (xs.length < 5) ===> ∀ (xs : List Nat), 4 < List.length xs

-- ¬ (n - 3 < 5) ===> 4 < Nat.sub n 3
#testOptimize [ "NotLtNatCst_5" ] (norm-result: 1) ∀ (n : Nat), ¬ (n - 3 < 5) ===> ∀ (n : Nat), 4 < Nat.sub n 3

-- ¬ (n * 2 < 6) ===> 5 < Nat.mul 2 n
#testOptimize [ "NotLtNatCst_6" ] (norm-result: 1) ∀ (n : Nat), ¬ (n * 2 < 6) ===> ∀ (n : Nat), 5 < Nat.mul 2 n

-- ¬ (n < 2 ^ 3) ===> 7 < n
-- NOTE: the literal `2 ^ 3` is folded to `8` beforehand
#testOptimize [ "NotLtNatCst_7" ] (norm-result: 1) ∀ (n : Nat), ¬ (n < 2 ^ 3) ===> ∀ (n : Nat), 7 < n

-- (¬ (n < 5)) = (4 < n) ===> True
#testOptimize [ "NotLtNatCst_8" ] ∀ (n : Nat), (¬ (n < 5)) = (4 < n) ===> True

-- (¬ (n < 5)) = (5 ≤ n) ===> True
#testOptimize [ "NotLtNatCst_9" ] ∀ (n : Nat), (¬ (n < 5)) = (5 ≤ n) ===> True

-- ¬ (n < 5) → 4 < n ===> True
#testOptimize [ "NotLtNatCst_10" ] ∀ (n : Nat), ¬ (n < 5) → 4 < n ===> True

-- 5 ≤ n ===> 4 < n
-- NOTE: `5 ≤ n` is normalized to `¬ (n < 5)` beforehand
#testOptimize [ "NotLtNatCst_11" ] (norm-result: 1) ∀ (n : Nat), 5 ≤ n ===> ∀ (n : Nat), 4 < n

-- n ≥ 5 ===> 4 < n
#testOptimize [ "NotLtNatCst_12" ] (norm-result: 1) ∀ (n : Nat), n ≥ 5 ===> ∀ (n : Nat), 4 < n

-- ¬ (n ≤ 5) ===> 5 < n
-- NOTE: `n ≤ 5` is normalized to `¬ (5 < n)`, and `¬ (¬ e) ==> e`
#testOptimize [ "NotLtNatCst_13" ] (norm-result: 1) ∀ (n : Nat), ¬ (n ≤ 5) ===> ∀ (n : Nat), 5 < n

-- ¬ (n < 5) ∧ ¬ (n < 7) ===> 4 < n ∧ 6 < n
#testOptimize [ "NotLtNatCst_14" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (n < 5) ∧ ¬ (n < 7) ===> ∀ (n : Nat), 4 < n ∧ 6 < n

-- ¬ (n < 2) ∨ ¬ (n < 1) ===> 0 < n ∨ 1 < n
-- NOTE: reordering applied on commutative operators
#testOptimize [ "NotLtNatCst_15" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (n < 2) ∨ ¬ (n < 1) ===> ∀ (n : Nat), 0 < n ∨ 1 < n

-- ¬ (¬ (n < 5) ∧ ¬ (n < 7)) ===> ¬ (4 < n ∧ 6 < n)
-- NOTE: the rule is applied on the operands first, hence the de-morgan rule no longer applies
#testOptimize [ "NotLtNatCst_16" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (¬ (n < 5) ∧ ¬ (n < 7)) ===> ∀ (n : Nat), ¬ (4 < n ∧ 6 < n)

-- 1 < n → ¬ (n < 2) ===> True
-- NOTE: the normalized conclusion `1 < n` is in the hypotheses
#testOptimize [ "NotLtNatCst_17" ] ∀ (n : Nat), 1 < n → ¬ (n < 2) ===> True

-- ¬ (n < 5) → n = 4 ===> n < 5
-- NOTE: the normalized hypothesis `4 < n` reduces the conclusion to `False`
#testOptimize [ "NotLtNatCst_18" ] (norm-result: 1) ∀ (n : Nat), ¬ (n < 5) → n = 4 ===> ∀ (n : Nat), n < 5

-- ¬ (n < 5) → n < 5 → False ===> True
#testOptimize [ "NotLtNatCst_19" ] ∀ (n : Nat), ¬ (n < 5) → n < 5 → False ===> True


/-! Test cases for normalization rule `¬ (e < N) ==> "N - 1" < e` (with Type(e) = Nat) requiring
    a restart to further normalize the returned expression. -/

-- ¬ (3 + n < 5) ===> 1 < n
-- NOTE: `4 < 3 + n` is normalized to `1 < n`
#testOptimize [ "NotLtNatCstRestart_1" ] (norm-result: 1) ∀ (n : Nat), ¬ (3 + n < 5) ===> ∀ (n : Nat), 1 < n

-- ¬ (n + 1 < 5) ===> 3 < n
#testOptimize [ "NotLtNatCstRestart_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (n + 1 < 5) ===> ∀ (n : Nat), 3 < n

-- ¬ (n + 5 < 5) ===> True
-- NOTE: `4 < 5 + n` is normalized to `True`
#testOptimize [ "NotLtNatCstRestart_3" ] ∀ (n : Nat), ¬ (n + 5 < 5) ===> True

-- ¬ (n + 6 < 5) ===> True
#testOptimize [ "NotLtNatCstRestart_4" ] ∀ (n : Nat), ¬ (n + 6 < 5) ===> True

-- let m := n + 2; ¬ (m < 5) ===> 2 < n
#testOptimize [ "NotLtNatCstRestart_5" ] (norm-result: 1)
  ∀ (n : Nat), let m := n + 2; ¬ (m < 5) ===> ∀ (n : Nat), 2 < n

-- ¬ (7 < 5) ===> True
-- NOTE: `7 < 5` is folded to `False` beforehand
#testOptimize [ "NotLtNatCstRestart_6" ] ¬ ((7 : Nat) < 5) ===> True

-- ¬ (3 < 5) ===> False
#testOptimize [ "NotLtNatCstRestart_7" ] ¬ ((3 : Nat) < 5) ===> False

-- ¬ (n < 5) → ¬ (n < 3) ===> 4 < n → 2 < n
-- NOTE: no subsumption between literal lower bounds
#testOptimize [ "NotLtNatCstRestart_8" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (n < 5) → ¬ (n < 3) ===> ∀ (n : Nat), 4 < n → 2 < n


/-! Test cases for normalization rule `¬ (e < N) ==> "N - 1" < e` (with Type(e) = Int). -/

-- ¬ (i < 5) ===> 4 < i
#testOptimize [ "NotLtIntCst_1" ] (norm-result: 1) ∀ (i : Int), ¬ (i < 5) ===> ∀ (i : Int), Int.ofNat 4 < i

-- ¬ (i < 1) ===> 0 < i
#testOptimize [ "NotLtIntCst_2" ] (norm-result: 1) ∀ (i : Int), ¬ (i < 1) ===> ∀ (i : Int), Int.ofNat 0 < i

-- ¬ (i < 0) ===> -1 < i
-- NOTE: unlike `Nat`, `N = 0` is handled
#testOptimize [ "NotLtIntCst_3" ] (norm-result: 1) ∀ (i : Int), ¬ (i < 0) ===> ∀ (i : Int), Int.negSucc 0 < i

-- ¬ (i < -1) ===> -2 < i
#testOptimize [ "NotLtIntCst_4" ] (norm-result: 1) ∀ (i : Int), ¬ (i < -1) ===> ∀ (i : Int), Int.negSucc 1 < i

-- ¬ (i < -3) ===> -4 < i
#testOptimize [ "NotLtIntCst_5" ] (norm-result: 1) ∀ (i : Int), ¬ (i < -3) ===> ∀ (i : Int), Int.negSucc 3 < i

-- ¬ (-i < 5) ===> 4 < -i
#testOptimize [ "NotLtIntCst_6" ] (norm-result: 1) ∀ (i : Int), ¬ (-i < 5) ===> ∀ (i : Int), Int.ofNat 4 < Int.neg i

-- ¬ (-i < 0) ===> i < 1
#testOptimize [ "NotLtIntCst_7" ] (norm-result: 1) ∀ (i : Int), ¬ (-i < 0) ===> ∀ (i : Int), i < 1

-- ¬ (i * 2 < 6) ===> 5 < 2 * i
#testOptimize [ "NotLtIntCst_8" ] (norm-result: 1)
  ∀ (i : Int), ¬ (i * 2 < 6) ===> ∀ (i : Int), Int.ofNat 5 < Int.mul (Int.ofNat 2) i

-- (¬ (i < -3)) = (-4 < i) ===> True
#testOptimize [ "NotLtIntCst_9" ] ∀ (i : Int), (¬ (i < -3)) = (-4 < i) ===> True

-- ¬ (i < 5) → 4 < i ===> True
#testOptimize [ "NotLtIntCst_10" ] ∀ (i : Int), ¬ (i < 5) → 4 < i ===> True

-- ¬ (i < 0) → 0 ≤ i ===> True
#testOptimize [ "NotLtIntCst_11" ] ∀ (i : Int), ¬ (i < 0) → 0 ≤ i ===> True

-- 0 ≤ i → ¬ (i < 0) ===> True
#testOptimize [ "NotLtIntCst_12" ] ∀ (i : Int), 0 ≤ i → ¬ (i < 0) ===> True

-- 5 ≤ i ===> 4 < i
-- NOTE: `5 ≤ i` is normalized to `¬ (i < 5)` beforehand
#testOptimize [ "NotLtIntCst_13" ] (norm-result: 1) ∀ (i : Int), 5 ≤ i ===> ∀ (i : Int), Int.ofNat 4 < i

-- i ≥ 0 ===> -1 < i
#testOptimize [ "NotLtIntCst_14" ] (norm-result: 1) ∀ (i : Int), i ≥ 0 ===> ∀ (i : Int), Int.negSucc 0 < i

-- ¬ (i ≤ 5) ===> 5 < i
#testOptimize [ "NotLtIntCst_15" ] (norm-result: 1) ∀ (i : Int), ¬ (i ≤ 5) ===> ∀ (i : Int), Int.ofNat 5 < i

-- ¬ (i < 5) → ¬ (i < 3) ===> 4 < i → 2 < i
#testOptimize [ "NotLtIntCst_16" ] (norm-result: 1)
  ∀ (i : Int), ¬ (i < 5) → ¬ (i < 3) ===> ∀ (i : Int), Int.ofNat 4 < i → Int.ofNat 2 < i


/-! Test cases for normalization rule `¬ (e < N) ==> "N - 1" < e` (with Type(e) = Int) requiring
    a restart to further normalize the returned expression. -/

-- ¬ (3 + i < 5) ===> 1 < i
#testOptimize [ "NotLtIntCstRestart_1" ] (norm-result: 1) ∀ (i : Int), ¬ (3 + i < 5) ===> ∀ (i : Int), Int.ofNat 1 < i

-- ¬ (i + 1 < 5) ===> 3 < i
#testOptimize [ "NotLtIntCstRestart_2" ] (norm-result: 1) ∀ (i : Int), ¬ (i + 1 < 5) ===> ∀ (i : Int), Int.ofNat 3 < i

-- ¬ (i + 5 < 5) ===> -1 < i
#testOptimize [ "NotLtIntCstRestart_3" ] (norm-result: 1) ∀ (i : Int), ¬ (i + 5 < 5) ===> ∀ (i : Int), Int.negSucc 0 < i

-- ¬ (i + 6 < 5) ===> -2 < i
#testOptimize [ "NotLtIntCstRestart_4" ] (norm-result: 1) ∀ (i : Int), ¬ (i + 6 < 5) ===> ∀ (i : Int), Int.negSucc 1 < i

-- ¬ (i - 3 < 5) ===> 7 < i
#testOptimize [ "NotLtIntCstRestart_5" ] (norm-result: 1) ∀ (i : Int), ¬ (i - 3 < 5) ===> ∀ (i : Int), Int.ofNat 7 < i

-- ¬ (7 < 5) ===> True
#testOptimize [ "NotLtIntCstRestart_6" ] ¬ ((7 : Int) < 5) ===> True

-- ¬ (-7 < 5) ===> False
#testOptimize [ "NotLtIntCstRestart_7" ] ¬ ((-7 : Int) < 5) ===> False

-- i ≥ 0 → i + 1 ≥ 0 ===> True
-- Reduce to True by the following steps:
--  i ≥ 0 ==> ¬ (i < 0) ==> -1 < i with ¬ (i < -1) and -2 < i deduced as hypothesis facts
--  i + 1 ≥ 0 ==> ¬ (i + 1 < 0) ==> ¬ (i < -1) ==> -2 < i ==> True with hypothesis fact
#testOptimize [ "NotLtIntCstRestart_8" ] (norm-result: 1)
  ∀ (i : Int), i ≥ 0 → i + 1 ≥ 0 ===> True

-- ¬ (-i < 5) → -5 < i ===> 4 < -i → -5 < i
-- NOTE: `4 < -i` is not normalized to `i < -4` (only `0 < -e` is)
#testOptimize [ "NotLtIntCstRestart_9" ] (norm-result: 1)
  ∀ (i : Int), ¬ (-i < 5) → -5 < i ===> ∀ (i : Int), Int.ofNat 4 < Int.neg i → Int.negSucc 4 < i


/-! Test cases for normalization rule `¬ (N < e) ==> e < "N + 1"` (with Type(e) = Nat ∧ N ≠ 0). -/

-- ¬ (5 < n) ===> n < 6
#testOptimize [ "NotGtNatCst_1" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < n) ===> ∀ (n : Nat), n < 6

-- ¬ (n > 5) ===> n < 6
#testOptimize [ "NotGtNatCst_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (n > 5) ===> ∀ (n : Nat), n < 6

-- ¬ (5 < f n) ===> f n < 6
#testOptimize [ "NotGtNatCst_3" ] (norm-result: 1)
  ∀ (n : Nat) (f : Nat → Nat), ¬ (5 < f n) ===> ∀ (n : Nat) (f : Nat → Nat), f n < 6

-- ¬ (5 < n + m) ===> Nat.add n m < 6
#testOptimize [ "NotGtNatCst_4" ] (norm-result: 1) ∀ (n m : Nat), ¬ (5 < n + m) ===> ∀ (n m : Nat), Nat.add n m < 6

-- ¬ (5 < n - 2) ===> Nat.sub n 2 < 6
#testOptimize [ "NotGtNatCst_5" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < n - 2) ===> ∀ (n : Nat), Nat.sub n 2 < 6

-- ¬ (5 < 2 * n) ===> Nat.mul 2 n < 6
#testOptimize [ "NotGtNatCst_6" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < 2 * n) ===> ∀ (n : Nat), Nat.mul 2 n < 6

-- ¬ (2 ^ 3 < n) ===> n < 9
-- NOTE: the literal `2 ^ 3` is folded to `8` beforehand
#testOptimize [ "NotGtNatCst_7" ] (norm-result: 1) ∀ (n : Nat), ¬ (2 ^ 3 < n) ===> ∀ (n : Nat), n < 9

-- (¬ (5 < n)) = (n < 6) ===> True
#testOptimize [ "NotGtNatCst_8" ] ∀ (n : Nat), (¬ (5 < n)) = (n < 6) ===> True

-- ¬ (5 < n) → n < 6 ===> True
#testOptimize [ "NotGtNatCst_9" ] ∀ (n : Nat), ¬ (5 < n) → n < 6 ===> True

-- n ≤ 5 ===> n < 6
-- NOTE: `n ≤ 5` is normalized to `¬ (5 < n)` beforehand
#testOptimize [ "NotGtNatCst_10" ] (norm-result: 1) ∀ (n : Nat), n ≤ 5 ===> ∀ (n : Nat), n < 6

-- ¬ (n ≥ 6) ===> n < 6
-- NOTE: `n ≥ 6` is normalized to `¬ (n < 6)` and then to `5 < n` (see `¬ (e < N) ==> "N - 1" < e`)
#testOptimize [ "NotGtNatCst_11" ] (norm-result: 1) ∀ (n : Nat), ¬ (n ≥ 6) ===> ∀ (n : Nat), n < 6

-- ¬ (5 < n) ∧ ¬ (n < 3) ===> n < 6 ∧ 2 < n
#testOptimize [ "NotGtNatCst_12" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (5 < n) ∧ ¬ (n < 3) ===> ∀ (n : Nat), n < 6 ∧ 2 < n

-- ¬ (2 < n) ∨ ¬ (3 < n) ===> n < 3 ∨ n < 4
#testOptimize [ "NotGtNatCst_13" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (2 < n) ∨ ¬ (3 < n) ===> ∀ (n : Nat), n < 3 ∨ n < 4

-- ¬ (¬ (5 < n) ∧ ¬ (n < 3)) ===> ¬ (n < 6 ∧ 2 < n)
-- NOTE: the rule is applied on the operands first, hence the de-morgan rule no longer applies
#testOptimize [ "NotGtNatCst_14" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (¬ (5 < n) ∧ ¬ (n < 3)) ===> ∀ (n : Nat), ¬ (n < 6 ∧ 2 < n)

-- ¬ (5 < n) → n < 7 ===> True
-- NOTE: `n < 7` is derived from the normalized hypothesis `n < 6`
#testOptimize [ "NotGtNatCst_15" ] ∀ (n : Nat), ¬ (5 < n) → n < 7 ===> True

-- ¬ (5 < n) → n = 6 ===> 5 < n
-- NOTE: the normalized hypothesis `n < 6` reduces the conclusion to `False`, and `n < 6 → False`
--       is normalized to `¬ (n < 6)` and finally to `5 < n`
#testOptimize [ "NotGtNatCst_16" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < n) → n = 6 ===> ∀ (n : Nat), 5 < n

-- ¬ (5 < n) → 5 < n ===> 5 < n
#testOptimize [ "NotGtNatCst_17" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < n) → 5 < n ===> ∀ (n : Nat), 5 < n

-- ¬ (5 < n) → 6 < n ===> 5 < n
-- NOTE: `6 < n` is reduced to `False` by the normalized hypothesis `n < 6` (see `predCstLTInHyp`)
#testOptimize [ "NotGtNatCst_18" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < n) → 6 < n ===> ∀ (n : Nat), 5 < n


/-! Test cases for normalization rule `¬ (N < e) ==> e < "N + 1"` (with Type(e) = Nat) requiring
    a restart to further normalize the returned expression. -/

-- n < 6 → ¬ (5 < n) ===> True
-- NOTE: the returned `n < 6` is found in the hypothesis map after restart
#testOptimize [ "NotGtNatCstRestart_1" ] ∀ (n : Nat), n < 6 → ¬ (5 < n) ===> True

-- ¬ (5 < 3 + n) ===> n < 3
-- NOTE: `5 < 3 + n` is normalized to `2 < n` beforehand
#testOptimize [ "NotGtNatCstRestart_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < 3 + n) ===> ∀ (n : Nat), n < 3

-- ¬ (5 < n + 7) ===> False
-- NOTE: `5 < 7 + n` is simplified to `True` beforehand
#testOptimize [ "NotGtNatCstRestart_3" ] ∀ (n : Nat), ¬ (5 < n + 7) ===> False

-- ¬ (5 < 5 + n) ===> 0 = n
-- NOTE: `5 < 5 + n` is normalized to `0 < n` beforehand, and `¬ (0 < n) ==> 0 = n`
#testOptimize [ "NotGtNatCstRestart_4" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 < 5 + n) ===> ∀ (n : Nat), 0 = n

-- let m := n + 2; ¬ (5 < m) ===> n < 4
#testOptimize [ "NotGtNatCstRestart_5" ] (norm-result: 1)
  ∀ (n : Nat), let m := n + 2; ¬ (5 < m) ===> ∀ (n : Nat), n < 4

-- ¬ (5 < 7) ===> False
-- NOTE: `5 < 7` is folded to `True` beforehand
#testOptimize [ "NotGtNatCstRestart_6" ] ¬ ((5 : Nat) < 7) ===> False

-- ¬ (7 < 5) ===> True
#testOptimize [ "NotGtNatCstRestart_7" ] ¬ ((7 : Nat) < 5) ===> True

-- ¬ (5 < n) → ¬ (3 < n) ===> n < 6 → n < 4
-- NOTE: no subsumption between literal upper bounds
#testOptimize [ "NotGtNatCstRestart_8" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (5 < n) → ¬ (3 < n) ===> ∀ (n : Nat), n < 6 → n < 4

-- ¬ (5 < n) → 4 < n ===> n < 6 → 4 < n
#testOptimize [ "NotGtNatCstRestart_9" ] (norm-result: 1)
  ∀ (n : Nat), ¬ (5 < n) → 4 < n ===> ∀ (n : Nat), n < 6 → 4 < n


/-! Test cases for normalization rule `¬ (N < e) ==> e < "N + 1"` (with Type(e) = Int). -/

-- ¬ (5 < i) ===> i < 6
#testOptimize [ "NotGtIntCst_1" ] (norm-result: 1) ∀ (i : Int), ¬ (5 < i) ===> ∀ (i : Int), i < Int.ofNat 6

-- ¬ (0 < i) ===> i < 1
-- NOTE: unlike `Nat`, `N = 0` is handled
#testOptimize [ "NotGtIntCst_2" ] (norm-result: 1) ∀ (i : Int), ¬ (0 < i) ===> ∀ (i : Int), i < Int.ofNat 1

-- ¬ (-1 < i) ===> i < 0
#testOptimize [ "NotGtIntCst_3" ] (norm-result: 1) ∀ (i : Int), ¬ (-1 < i) ===> ∀ (i : Int), i < Int.ofNat 0

-- ¬ (-3 < i) ===> i < -2
#testOptimize [ "NotGtIntCst_4" ] (norm-result: 1) ∀ (i : Int), ¬ (-3 < i) ===> ∀ (i : Int), i < Int.negSucc 1

-- ¬ (5 < -i) ===> -i < 6
#testOptimize [ "NotGtIntCst_5" ] (norm-result: 1) ∀ (i : Int), ¬ (5 < -i) ===> ∀ (i : Int), Int.neg i < Int.ofNat 6

-- ¬ (5 < i * 2) ===> 2 * i < 6
#testOptimize [ "NotGtIntCst_6" ] (norm-result: 1)
  ∀ (i : Int), ¬ (5 < i * 2) ===> ∀ (i : Int), Int.mul (Int.ofNat 2) i < Int.ofNat 6

-- (¬ (-3 < i)) = (i < -2) ===> True
#testOptimize [ "NotGtIntCst_7" ] ∀ (i : Int), (¬ (-3 < i)) = (i < -2) ===> True

-- ¬ (5 < i) → i < 6 ===> True
#testOptimize [ "NotGtIntCst_8" ] ∀ (i : Int), ¬ (5 < i) → i < 6 ===> True

-- i ≤ 5 ===> i < 6
-- NOTE: `i ≤ 5` is normalized to `¬ (5 < i)` beforehand
#testOptimize [ "NotGtIntCst_9" ] (norm-result: 1) ∀ (i : Int), i ≤ 5 ===> ∀ (i : Int), i < Int.ofNat 6

-- i ≤ -1 ===> i < 0
#testOptimize [ "NotGtIntCst_10" ] (norm-result: 1) ∀ (i : Int), i ≤ -1 ===> ∀ (i : Int), i < Int.ofNat 0

-- ¬ (5 < i) → i < 7 ===> True
-- NOTE: `i < 7` is derived from the normalized hypothesis `i < 6`
#testOptimize [ "NotGtIntCst_11" ] ∀ (i : Int), ¬ (5 < i) → i < 7 ===> True

-- ¬ (5 < i) → 6 < i ===> 5 < i
-- NOTE: the normalized hypothesis `i < 6` reduces the conclusion to `False`
#testOptimize [ "NotGtIntCst_12" ] (norm-result: 1) ∀ (i : Int), ¬ (5 < i) → 6 < i ===> ∀ (i : Int), Int.ofNat 5 < i

-- ¬ (0 < i) → 0 < i ===> 0 < i
#testOptimize [ "NotGtIntCst_13" ] (norm-result: 1) ∀ (i : Int), ¬ (0 < i) → 0 < i ===> ∀ (i : Int), Int.ofNat 0 < i

-- ¬ (5 < i) → 4 < i ===> i < 6 → 4 < i
#testOptimize [ "NotGtIntCst_14" ] (norm-result: 1)
  ∀ (i : Int), ¬ (5 < i) → 4 < i ===> ∀ (i : Int), i < Int.ofNat 6 → Int.ofNat 4 < i


/-! Test cases for normalization rule `¬ (N < e) ==> e < "N + 1"` (with Type(e) = Int) requiring
    a restart to further normalize the returned expression. -/

-- ¬ (-5 < -i) ===> 4 < i
-- NOTE: the returned `-i < -4` is normalized to `4 < i` (see rule `Int.neg e < N ==> "(Int.neg N)" < e`)
#testOptimize [ "NotGtIntCstRestart_1" ] (norm-result: 1) ∀ (i : Int), ¬ (-5 < -i) ===> ∀ (i : Int), Int.ofNat 4 < i

-- ¬ (-1 < -i) ===> 0 < i
-- NOTE: the returned `-i < 0` is normalized to `0 < i` (see rule `-e < 0 ==> 0 < e`)
#testOptimize [ "NotGtIntCstRestart_2" ] (norm-result: 1) ∀ (i : Int), ¬ (-1 < -i) ===> ∀ (i : Int), Int.ofNat 0 < i

-- i ≤ 5 → ¬ (5 < i) ===> True
-- NOTE: the returned `i < 6` is found in the hypothesis map after restart
#testOptimize [ "NotGtIntCstRestart_3" ] ∀ (i : Int), i ≤ 5 → ¬ (5 < i) ===> True

-- ¬ (5 < 3 + i) ===> i < 3
-- NOTE: `5 < 3 + i` is normalized to `2 < i` beforehand
#testOptimize [ "NotGtIntCstRestart_4" ] (norm-result: 1) ∀ (i : Int), ¬ (5 < 3 + i) ===> ∀ (i : Int), i < Int.ofNat 3

-- ¬ (5 < i + 7) ===> i < -1
#testOptimize [ "NotGtIntCstRestart_5" ] (norm-result: 1) ∀ (i : Int), ¬ (5 < i + 7) ===> ∀ (i : Int), i < Int.negSucc 0

-- ¬ (5 < i - 3) ===> i < 9
#testOptimize [ "NotGtIntCstRestart_6" ] (norm-result: 1) ∀ (i : Int), ¬ (5 < i - 3) ===> ∀ (i : Int), i < Int.ofNat 9

-- ¬ (-7 < -5) ===> False
-- NOTE: `-7 < -5` is folded to `True` beforehand
#testOptimize [ "NotGtIntCstRestart_7" ] ¬ ((-7 : Int) < -5) ===> False

-- ¬ (5 < i) → ¬ (3 < i) ===> i < 6 → i < 4
#testOptimize [ "NotGtIntCstRestart_8" ] (norm-result: 1)
  ∀ (i : Int), ¬ (5 < i) → ¬ (3 < i) ===> ∀ (i : Int), i < Int.ofNat 6 → i < Int.ofNat 4


/-! Test cases to ensure that the normalization rules on literal bounds are inverse of each other:
     - `¬ (e < N) ==> "N - 1" < e`
     - `¬ (N < e) ==> e < "N + 1"`
-/

-- ¬ (¬ (n < 5)) ===> n < 5 (with Type(n) = Nat)
#testOptimize [ "NotLtCstRoundTrip_1" ] (norm-result: 1) ∀ (n : Nat), ¬ (¬ (n < 5)) ===> ∀ (n : Nat), n < 5

-- ¬ (¬ (5 < n)) ===> 5 < n (with Type(n) = Nat)
#testOptimize [ "NotLtCstRoundTrip_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (¬ (5 < n)) ===> ∀ (n : Nat), 5 < n

-- ¬ (¬ (i < 5)) ===> i < 5 (with Type(i) = Int)
#testOptimize [ "NotLtCstRoundTrip_3" ] (norm-result: 1) ∀ (i : Int), ¬ (¬ (i < 5)) ===> ∀ (i : Int), i < Int.ofNat 5

-- ¬ (¬ (5 < i)) ===> 5 < i (with Type(i) = Int)
#testOptimize [ "NotLtCstRoundTrip_4" ] (norm-result: 1) ∀ (i : Int), ¬ (¬ (5 < i)) ===> ∀ (i : Int), Int.ofNat 5 < i

-- ¬ (5 ≤ n) ===> n < 5 (with Type(n) = Nat)
-- NOTE: `5 ≤ n` is normalized to `4 < n`, and `¬ (4 < n)` to `n < 5`
#testOptimize [ "NotLtCstRoundTrip_5" ] (norm-result: 1) ∀ (n : Nat), ¬ (5 ≤ n) ===> ∀ (n : Nat), n < 5

-- ¬ (¬ (i < -3)) ===> i < -3 (with Type(i) = Int)
#testOptimize [ "NotLtCstRoundTrip_6" ] (norm-result: 1) ∀ (i : Int), ¬ (¬ (i < -3)) ===> ∀ (i : Int), i < Int.negSucc 2


/-! Test cases to ensure that the following normalization rules are not applied wrongly:
     - `¬ (e < N) ==> "N - 1" < e` (with Type(e) = Nat ∧ N ≠ 0)
     - `¬ (e < N) ==> "N - 1" < e` (with Type(e) = Int)
     - `¬ (N < e) ==> e < "N + 1"` (with Type(e) = Nat ∧ N ≠ 0)
     - `¬ (N < e) ==> e < "N + 1"` (with Type(e) = Int)
-/

-- ¬ (n < 0) ===> True (with Type(n) = Nat)
-- NOTE: `n < 0` is reduced to `False` beforehand (`N ≠ 0` side condition)
#testOptimize [ "NotLtCstUnchanged_1" ] ∀ (n : Nat), ¬ (n < 0) ===> True

-- ¬ (0 < n) ===> 0 = n (with Type(n) = Nat)
-- NOTE: `¬ (0 < e) ==> 0 = e` takes precedence (`N ≠ 0` side condition)
#testOptimize [ "NotLtCstUnchanged_2" ] (norm-result: 1) ∀ (n : Nat), ¬ (0 < n) ===> ∀ (n : Nat), 0 = n

-- ¬ (n < m) ===> ¬ (n < m) (with Type(n) = Type(m) = Nat)
#testOptimize [ "NotLtCstUnchanged_3" ] ∀ (n m : Nat), ¬ (n < m) ===> ∀ (n m : Nat), ¬ (n < m)

-- ¬ (i < j) ===> ¬ (i < j) (with Type(i) = Type(j) = Int)
#testOptimize [ "NotLtCstUnchanged_4" ] ∀ (i j : Int), ¬ (i < j) ===> ∀ (i j : Int), ¬ (i < j)

-- ¬ (s < "b") ===> ¬ (s < "b") (with Type(s) = String)
#testOptimize [ "NotLtCstUnchanged_5" ] ∀ (s : String), ¬ (s < "b") ===> ∀ (s : String), ¬ (s < "b")

-- ¬ (b < true) ===> ¬ (b < true) (with Type(b) = Bool)
#testOptimize [ "NotLtCstUnchanged_6" ] ∀ (b : Bool), ¬ (b < true) ===> ∀ (b : Bool), ¬ (b < true)

-- ¬ (false < b) ===> ¬ (false < b) (with Type(b) = Bool)
#testOptimize [ "NotLtCstUnchanged_7" ] ∀ (b : Bool), ¬ (false < b) ===> ∀ (b : Bool), ¬ (false < b)

-- ¬ (x < y) ===> ¬ (x < y) (with Type(x) = Type(y) = α)
#testOptimize [ "NotLtCstUnchanged_8" ]
  ∀ (α : Type) [LT α] (x y : α), ¬ (x < y) ===> ∀ (α : Type) [LT α] (x y : α), ¬ (x < y)

end Tests.OptimizeNot
