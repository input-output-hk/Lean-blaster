import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Test.OptimizeEq

/-! ## Test objectives to validate normalization and simplification rules on ``Eq -/

-- False = True ===> False
#testOptimize [ "EqFalseTrue" ] False = True ===> False

-- True = False ===> False
#testOptimize [ "EqTrueFalse" ] True = False ===> False

-- False = a ===> ¬ a
#testOptimize [ "EqFalseLeft" ] ∀ (a : Prop), False = a ===> ∀ (a : Prop), ¬ a

-- a = False ===> ¬ a
#testOptimize [ "EqFalseRight" ] ∀ (a : Prop), a = False ===> ∀ (a : Prop), ¬ a

-- True = a ===> a
#testOptimize [ "EqTrueLeft" ] ∀ (a : Prop), True = a ===> ∀ (a : Prop), a

-- a = True ===> a
#testOptimize [ "EqTrueRight" ] ∀ (a : Prop), a = True ===> ∀ (a : Prop), a

-- a = a ===> True
#testOptimize [ "EqReflexive_1" ] ∀ (a : Prop), a = a ===> True

-- a = (a ∨ a)  ===> True
#testOptimize [ "EqReflexive_2" ] ∀ (a : Prop), a = (a ∨ a) ===> True

-- (a ∨ a) = a ===> True
#testOptimize [ "EqReflexive_3" ] ∀ (a : Prop), (a ∨ a) = a ===> True

-- ((b ∧ ¬ b) ∨ a) = a ===> True
#testOptimize [ "EqReflexive_4" ] ∀ (a b : Prop), ((b ∧ ¬ b) ∨ a) = a ===> True

-- (if c then a else b) = if c then a else b ===> True
#testOptimize [ "EqReflexive_5" ] ∀ (c : Bool) (a b : Prop), (if c then a else b) = if c then a else b ===> True

-- a = ¬ a ===> False
#testOptimize [ "EqNeq_1" ] ∀ (a : Prop), (a = ¬ a) ===> False

-- ¬ a = a ===> False
#testOptimize [ "EqNeq_2" ] ∀ (a : Prop), (¬ a = a) ===> False

-- a = (¬ (¬ a)) ===> True
#testOptimize [ "EqNeq_3" ] ∀ (a : Prop), (a = ¬ (¬ a)) ===> True

-- a = (¬ (¬ (¬ a))) ===> False
#testOptimize [ "EqNeq_4" ] ∀ (a : Prop), (a = ¬ (¬ (¬ a))) ===> False

-- a = ¬ b ===> a = ¬ b
#testOptimize [ "EqNeq_5" ] ∀ (a b : Prop), a = (¬ b) ===> ∀ (a b : Prop), a = (¬ b)

-- ¬ b = a ===> ¬ b = a
-- NOTE: reordering applied on operands
#testOptimize [ "EqNeq_6" ] ∀ (a b : Prop), (¬ b) = a ===> ∀ (a b : Prop), a = (¬ b)

-- a = !a ===> False
#testOptimize [ "EqNot_1" ] ∀ (a : Bool), a = !a ===> False

-- !a = a ===> False
#testOptimize [ "EqNot_2" ] ∀ (a : Bool), (!a) = a ===> False

-- a = (! (! a)) ===> True
#testOptimize [ "EqNot_3" ] ∀ (a : Bool), a = ! (!a) ===> True

-- a = (! (! (! a))) ===> False
#testOptimize [ "EqNot_4" ] ∀ (a : Bool), (a = ! (! (! a))) ===> False

-- a = ! b ===> a = ! b
#testOptimize [ "EqNot_5" ] ∀ (a b : Bool), a = !b ===> ∀ (a b : Bool), a = !b

-- ! b = a ===> ! b = a
-- NOTE: reordering applied on operands
#testOptimize [ "EqNot_6" ] ∀ (a b : Bool), (!b) = a ===> ∀ (a b : Bool), a = !b


-- a = b ===> a = b
#testOptimize [ "EqDiff_1" ] ∀ (a b : Prop), a = b ===> ∀ (a b : Prop), a = b

-- a = (a ∧ b) ===> a = (a ∧ b)
#testOptimize [ "EqDiff_2" ] ∀ (a b : Prop), a = (a ∧ b) ===> ∀ (a b : Prop), a = (a ∧ b)

-- (a ∧ b) = a ===> a = (a ∧ b)
#testOptimize [ "EqDiff_3" ] ∀ (a b : Prop), (a ∧ b) = a ===> ∀ (a b : Prop), a = (a ∧ b)


-- true = false ===> False
#testOptimize [ "EqConstructor_1" ] true = false ===> False

-- true = true ===> True
#testOptimize [ "EqConstructor_2" ] true = true ===> True

-- List.nil = List.nil ===> True
#testOptimize [ "EqConstructor_3" ] ∀ (α : Type), (List.nil : List α) = List.nil ===> True

-- List.nil = [1, 2, 3, 4] ===> False
#testOptimize [ "EqConstructor_4" ] List.nil = [1, 2, 3, 4] ===> False

variable (a : Nat)
variable (b : Nat)
variable (c : Nat)
-- List.nil = [a, b, c] ===> False
#testOptimize [ "EqConstructor_5" ] List.nil = [a, b, c] ===> False

-- [b, a, c] = [a, b, c] ===> [b, a, c] = [a, b, c]
-- Must remain uchanged as we don't know if a = b
-- NOTE: reordering applied on operands
#testOptimize [ "EqConstructor_6" ] [b, a, c] = [a, b, c] ===> [a, b, c] = [b, a, c]

-- [b, a, c] = [a, b] ===> False
#testOptimize [ "EqConstructor_7" ] [b, a, c] = [a, b] ===> False

-- [b, a, c] = [b, a, c] ===> True
#testOptimize [ "EqConstructor_8" ] [b, a, c] = [b, a, c] ===> True

inductive Color where
  | red : Color
  | blue : Color
  | yellow : Color

#testOptimize [ "EqConstructor_9" ] Color.red = Color.red ===> True
#testOptimize [ "EqConstructor_10" ] Color.red = Color.blue ===> False
#testOptimize [ "EqConstructor_11" ] Color.red = Color.yellow ===> False

-- x = Color.red ===> x = Color.red
-- NOTE: reordering applied on operands
#testOptimize [ "EqConstructor_12" ] ∀ (x : Color), x = Color.red ===> ∀ (x : Color), Color.red = x

-- List.nil : List α = List.nil : List α ===> True
#testOptimize [ "EqConstructor_13" ] ∀ (α : Type), (List.nil : List α) = (List.nil : List α) ===> True

-- List.nil = [x, y, z] ===> False
#testOptimize [ "EqConstructor_14" ] ∀ (α : Type) (x y z : α), List.nil = [x, y, z] ===> False

-- [x, y] = [x, y, z] ===> False
#testOptimize [ "EqConstructor_15" ] ∀ (α : Type) (x y z : α), [x, y] = [x, y, z] ===> False

-- [z, y] = [x, y, z] ===> False
#testOptimize [ "EqConstructor_15" ] ∀ (α : Type) (x y z : α), [z, y] = [x, y, z] ===> False

-- [a + b, c] = [a + b, c, b] ===> False
#testOptimize [ "EqConstructor_16" ] [a + b, c] = [a + b, c, b] ===> False

-- [b + a, c] = [a + c, c] ===> [Nat.add b a, c] = [Nat.add a c, c]
-- Must remain unchanged
-- NOTE: reordering applied on operands
-- NOTE: resolving + to Nat.add
#testOptimize [ "EqConstructor_17" ] [b + a, c] = [a + c, c] ===> [Nat.add a b, c] = [Nat.add a c, c]

-- [f x, y] = [f x, y, z] ==> False
#testOptimize [ "EqConstructor_18" ] ∀ (α : Type) (f : α -> α) (x y z : α), [f x, y] = [f x, y, z] ===> False

-- [f x, z] = [f y, z] ==> [f x, z] = [f y, z]
-- Must remain unchanged
#testOptimize [ "EqConstructor_19" ] ∀ (α : Type) (f : α -> α) (x y z : α), [f x, z] = [f y, z] ===>
                                     ∀ (α : Type) (f : α -> α) (x y z : α), [f x, z] = [f y, z]

-- [b + a, c] = [a + c, c, b] ===> False
-- Must remain unchanged
#testOptimize [ "EqConstructor_20" ] [b + a, c] = [a + c, c, b] ===> False

-- (10 : Nat) = 10 ===> True
#testOptimize [ "EqNatConstructor_1" ] (10 : Nat) = 10 ===> True

-- 10 = 100 ===> False
#testOptimize [ "EqNatConstructor_2" ] (10 : Nat) = 100 ===> False

-- ∀ (x : Nat), (x = 234) ===> ∀ (x : Nat), (x = 234)
-- NOTE: We here provide the internal representation to ensure that 234 is properly reduced to `Expr.lit (Literal.natVal 234)`
def eqNatConstructor_3 : Expr :=
  Lean.Expr.forallE `x
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `Nat []))
        (Lean.Expr.lit (Lean.Literal.natVal 234)))
      (Lean.Expr.bvar 0))
    (Lean.BinderInfo.default)

elab "eqNatConstructor_3" : term => return eqNatConstructor_3

-- ∀ (n m : Nat), [50 - n, m] = [10 - n, m] ===> ∀ (n m : Nat), [Nat.sub 50 n, m] = [Nat.sub 10 n, m]
-- Must remain unchanged
def eqNatConstructor_4 : Expr :=
Lean.Expr.forallE `n
  (Lean.Expr.const `Nat [])
  (Lean.Expr.forallE `m
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)])
          (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Nat [])))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `Nat.sub []) (Lean.Expr.lit (Lean.Literal.natVal 10)))
              (Lean.Expr.bvar 1)))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
              (Lean.Expr.bvar 0))
            (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `Nat.sub []) (Lean.Expr.lit (Lean.Literal.natVal 50)))
            (Lean.Expr.bvar 1)))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.bvar 0))
          (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)
elab "eqNatConstructor_4" : term => return eqNatConstructor_4

#testOptimize [ "EqNatConstructor_4" ] ∀ (n m : Nat), [50 - n, m] = [10 - n, m] ===> eqNatConstructor_4

-- ∀ (n m : Nat), [n * 50, m] = [10 * n, m] ===> ∀ (n m : Nat), [Nat.mul 50 n, m] = [Nat.mul 10 n, m]
-- Must remain unchanged
def eqNatConstructor_5 : Expr :=
Lean.Expr.forallE `n
  (Lean.Expr.const `Nat [])
  (Lean.Expr.forallE `m
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)])
          (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Nat [])))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `Nat.mul []) (Lean.Expr.lit (Lean.Literal.natVal 10)))
              (Lean.Expr.bvar 1)))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
              (Lean.Expr.bvar 0))
            (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `Nat.mul []) (Lean.Expr.lit (Lean.Literal.natVal 50)))
            (Lean.Expr.bvar 1)))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.bvar 0))
          (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)
elab "eqNatConstructor_5" : term => return eqNatConstructor_5

#testOptimize [ "EqNatConstructor_5" ] ∀ (n m : Nat), [50 * n, m] = [10 * n, m] ===> eqNatConstructor_5

-- ∀ (n m : Nat), [n / 50, m] = [n / 10, m] ===> ∀ (n m : Nat), [Nat.div n 50, m] = [Nat.div n 10, m]
-- Must remain unchanged
def eqNatConstructor_6 : Expr :=
 Lean.Expr.forallE `n
  (Lean.Expr.const `Nat [])
  (Lean.Expr.forallE `m
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)])
          (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Nat [])))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `Nat.div []) (Lean.Expr.bvar 1))
              (Lean.Expr.lit (Lean.Literal.natVal 10))))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
              (Lean.Expr.bvar 0))
            (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `Nat.div []) (Lean.Expr.bvar 1))
            (Lean.Expr.lit (Lean.Literal.natVal 50))))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.bvar 0))
          (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)
elab "eqNatConstructor_6" : term => return eqNatConstructor_6

#testOptimize [ "EqNatConstructor_6" ] ∀ (n m : Nat), [n / 50, m] = [n / 10, m] ===> eqNatConstructor_6

-- ∀ (n m : Nat), [n + 50, m] = [n + 10, m] ===> ∀ (n m : Nat), [Nat.add 50 n, m] = [Nat.add 10 n, m]
-- NOTE: Unlike Nat.sub, Nat.mul and Nat.div, we should be able to state that equality
-- in this case must result to ``False.
-- We keep this as is for the time being until more complex simplifications are considered.
def eqNatConstructor_7 : Expr :=
 Lean.Expr.forallE `n
  (Lean.Expr.const `Nat [])
  (Lean.Expr.forallE `m
    (Lean.Expr.const `Nat [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)])
          (Lean.Expr.app (Lean.Expr.const `List [Lean.Level.zero]) (Lean.Expr.const `Nat [])))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `Nat.add []) (Lean.Expr.lit (Lean.Literal.natVal 10)))
              (Lean.Expr.bvar 1)))
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
              (Lean.Expr.bvar 0))
            (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
      (Lean.Expr.app
        (Lean.Expr.app
          (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `Nat.add []) (Lean.Expr.lit (Lean.Literal.natVal 50)))
            (Lean.Expr.bvar 1)))
        (Lean.Expr.app
          (Lean.Expr.app
            (Lean.Expr.app (Lean.Expr.const `List.cons [Lean.Level.zero]) (Lean.Expr.const `Nat []))
            (Lean.Expr.bvar 0))
          (Lean.Expr.app (Lean.Expr.const `List.nil [Lean.Level.zero]) (Lean.Expr.const `Nat [])))))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)

elab "eqNatConstructor_7" : term => return eqNatConstructor_7

#testOptimize [ "EqNatConstructor_7" ] ∀ (n m : Nat), [n + 50, m] = [n + 10, m] ===> eqNatConstructor_7

-- 430 : Int = 430 : Int ===> True
#testOptimize [ "EqIntConstructor_1" ] (430 : Int) = 430 ===> True

-- 40 = 2300 ===> False
#testOptimize [ "EqIntConstructor_2" ] (40 : Int) = 2300 ===> False

-- -53 = -53 ===> True
#testOptimize [ "EqIntConstructor_3" ] (-53 : Int) = -53 ===> True

-- -430 = 430 ===> False
#testOptimize [ "EqIntConstructor_4" ] (-430 : Int) = 430 ===> False

-- ∀ (x : Int), (x = 1234) ===> ∀ (x : Int), (x = 1234)
-- NOTE: We here provide the internal representation to ensure that 1234 is properly reduced to `Int.ofNat (Expr.lit (Literal.natVal 1234))`
def eqIntConstructor_5 : Expr :=
  Lean.Expr.forallE `x
    (Lean.Expr.const `Int [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `Int []))
        (Lean.Expr.app (Lean.Expr.const `Int.ofNat []) (Lean.Expr.lit (Lean.Literal.natVal 1234))))
      (Lean.Expr.bvar 0))
    (Lean.BinderInfo.default)

elab "eqIntConstructor_5" : term => return eqIntConstructor_5

#testOptimize [ "EqIntConstructor_5" ] ∀ (x : Int), (x = 1234) ===> eqIntConstructor_5

-- ∀ (x : Int), (x = -453) ===> ∀ (x : Int), (x = -453)
-- NOTE: We here provide the internal representation to ensure that -453 is properly reduced to `Int.negSucc (Expr.lit (Literal.natVal 452))`
def eqIntConstructor_6 : Expr :=
  Lean.Expr.forallE `x
    (Lean.Expr.const `Int [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `Int []))
        (Lean.Expr.app (Lean.Expr.const `Int.negSucc []) (Lean.Expr.lit (Lean.Literal.natVal 452))))
      (Lean.Expr.bvar 0))
    (Lean.BinderInfo.default)

elab "eqIntConstructor_6" : term => return eqIntConstructor_6

#testOptimize [ "EqIntConstructor_6" ] ∀ (x : Int), x = -453 ===> eqIntConstructor_6

/-! Int.ofNat e1 = Int.neg (Int.ofNat e2) ==> 0 = e1 ∧ 0 = e2. -/

-- ∀ (m : Nat), Int.ofNat 3 = - Int.ofNat m ===> False
#testOptimize [ "EqIntOfNatNegOfNat_1" ] ∀ (m : Nat), Int.ofNat 3 = - Int.ofNat m ===> False

-- ∀ (m : Nat), Int.ofNat m = - Int.ofNat (m + 1) ===> False
#testOptimize [ "EqIntOfNatNegOfNat_2" ] ∀ (m : Nat), Int.ofNat m = - Int.ofNat (m + 1) ===> False

-- ∀ (m k : Nat), Int.ofNat k = - Int.ofNat (5 + m) ===> False
#testOptimize [ "EqIntOfNatNegOfNat_3" ] ∀ (m k : Nat), Int.ofNat k = - Int.ofNat (5 + m) ===> False

-- ∀ (m : Nat), Int.ofNat m = Int.negSucc 2 ===> False
-- NOTE: `-3` is normalized to `Int.negSucc 2` (constructor mismatch)
#testOptimize [ "EqIntOfNatNegOfNat_4" ] ∀ (m : Nat), Int.ofNat m = -3 ===> False

-- ∀ (m : Nat), Int.ofNat m = - Int.negSucc m ===> False
-- NOTE: not an instance of the rule: `- Int.negSucc m` is positive, i.e., `Int.neg (Int.neg (Int.ofNat (1 + m)))`
--       folds to `Int.ofNat (1 + m)`, and `m = 1 + m` is then refuted by the arithmetic rules.
#testOptimize [ "EqIntOfNatNegOfNat_5" ] ∀ (m : Nat), Int.ofNat m = - Int.negSucc m ===> False

-- ∀ (m : Nat), 0 = - Int.ofNat m ===> ∀ (m : Nat), 0 = m
-- NOTE: no reduction to False: both operands can be zero
#testOptimize [ "EqIntOfNatNegOfNat_6" ] (norm-result: 1)
  ∀ (m : Nat), (0 : Int) = - Int.ofNat m ===> ∀ (m : Nat), 0 = m

-- ∀ (m k : Nat), Int.ofNat k = - Int.ofNat m ===> ∀ (m k : Nat), 0 = m ∧ 0 = k
-- NOTE: no reduction to False: both operands can be zero
#testOptimize [ "EqIntOfNatNegOfNat_7" ] (norm-result: 1)
  ∀ (m k : Nat), Int.ofNat k = - Int.ofNat m ===> ∀ (m k : Nat), 0 = m ∧ 0 = k

-- ∀ (m k : Nat), 0 < k → Int.ofNat k = - Int.ofNat m ===> ∀ (k : Nat), 0 = k
-- NOTE: `k` is known to be non-zero from the hypothesis, hence the equality reduces to `False`
--       and `0 < k → False` is normalized to `0 = k`.
#testOptimize [ "EqIntOfNatNegOfNat_8" ] (norm-result: 1)
  ∀ (m k : Nat), 0 < k → Int.ofNat k = - Int.ofNat m ===> ∀ (k : Nat), 0 = k

-- ∀ (m k : Nat), Int.ofNat (m + 1) = - Int.ofNat k ===> False
-- NOTE: `0 = 1 + m` is refuted by the arithmetic rules, hence the conjunction reduces to `False`
#testOptimize [ "EqIntOfNatNegOfNat_9" ] ∀ (m k : Nat), Int.ofNat (m + 1) = - Int.ofNat k ===> False

-- ∀ (m k : Nat), 0 < m → Int.ofNat k = - Int.ofNat m ===> ∀ (m : Nat), 0 = m
-- NOTE: symmetric of `EqIntOfNatNegOfNat_8`: `m` is known to be non-zero from the hypothesis
#testOptimize [ "EqIntOfNatNegOfNat_10" ] (norm-result: 1)
  ∀ (m k : Nat), 0 < m → Int.ofNat k = - Int.ofNat m ===> ∀ (m : Nat), 0 = m

-- ∀ (m : Nat), Int.ofNat m = - Int.ofNat m ===> ∀ (m : Nat), 0 = m
-- NOTE: `0 = m ∧ 0 = m` is reduced to `0 = m`
#testOptimize [ "EqIntOfNatNegOfNat_11" ] (norm-result: 1)
  ∀ (m : Nat), Int.ofNat m = - Int.ofNat m ===> ∀ (m : Nat), 0 = m

-- ∀ (m k : Nat), 0 = k → Int.ofNat k = - Int.ofNat m ===> ∀ (m k : Nat), 0 = k → 0 = m
-- NOTE: `0 = k` holds by hypothesis, only `0 = m` remains
#testOptimize [ "EqIntOfNatNegOfNat_12" ] (norm-result: 1)
  ∀ (m k : Nat), 0 = k → Int.ofNat k = - Int.ofNat m ===> ∀ (m k : Nat), 0 = k → 0 = m

-- ∀ (m k : Nat), Int.ofNat k = - Int.ofNat m → k + m = 0 ===> True
-- NOTE: the conclusion follows from the hypotheses `0 = k` and `0 = m`
#testOptimize [ "EqIntOfNatNegOfNat_13" ]
  ∀ (m k : Nat), Int.ofNat k = - Int.ofNat m → k + m = 0 ===> True

-- ∀ (m k : Nat), ¬ (Int.ofNat k = - Int.ofNat m) ===> ∀ (m k : Nat), ¬ (0 = m ∧ 0 = k)
#testOptimize [ "EqIntOfNatNegOfNat_14" ] (norm-result: 1)
  ∀ (m k : Nat), ¬ (Int.ofNat k = - Int.ofNat m) ===> ∀ (m k : Nat), ¬ (0 = m ∧ 0 = k)

/-! Int.negSucc N = Int.neg (Int.ofNat e) ==> (N "+" 1) = e
    Int.negSucc N = Int.neg e ==> Int.ofNat (N "+" 1) = e
    NOTE: a normalized `Int.negSucc` always has a literal argument, `Int.negSucc m` is
          normalized to `Int.neg (Int.ofNat (1 + m))`. -/

-- ∀ (m : Nat), Int.negSucc 2 = - Int.ofNat m ===> ∀ (m : Nat), 3 = m
#testOptimize [ "EqIntNegSuccNegOfNat_1" ] (norm-result: 1)
  ∀ (m : Nat), Int.negSucc 2 = - Int.ofNat m ===> ∀ (m : Nat), 3 = m

-- ∀ (m : Nat), -3 = - Int.ofNat m ===> ∀ (m : Nat), 3 = m
-- NOTE: `-3` is normalized to `Int.negSucc 2`
#testOptimize [ "EqIntNegSuccNegOfNat_2" ] (norm-result: 1)
  ∀ (m : Nat), (-3 : Int) = - Int.ofNat m ===> ∀ (m : Nat), 3 = m

-- ∀ (m : Nat), Int.negSucc 4 = - Int.ofNat (m + 1) ===> ∀ (m : Nat), 4 = m
-- NOTE: `5 = 1 + m` is further simplified by the Nat rules (restart)
#testOptimize [ "EqIntNegSuccNegOfNat_3" ] (norm-result: 1)
  ∀ (m : Nat), Int.negSucc 4 = - Int.ofNat (m + 1) ===> ∀ (m : Nat), 4 = m

-- ∀ (m : Nat), Int.negSucc 0 = - Int.ofNat (m + 1) ===> ∀ (m : Nat), 0 = m
#testOptimize [ "EqIntNegSuccNegOfNat_4" ] (norm-result: 1)
  ∀ (m : Nat), Int.negSucc 0 = - Int.ofNat (m + 1) ===> ∀ (m : Nat), 0 = m

-- ∀ (m : Nat), Int.negSucc 2 = - Int.ofNat (m + 5) ===> False
-- NOTE: `3 = 5 + m` is refuted by the Nat rules
#testOptimize [ "EqIntNegSuccNegOfNat_5" ] ∀ (m : Nat), Int.negSucc 2 = - Int.ofNat (m + 5) ===> False

-- ∀ (m : Nat), Int.negSucc 2 = Int.negSucc m ===> ∀ (m : Nat), 2 = m
-- NOTE: the symbolic `Int.negSucc m` is normalized to `Int.neg (Int.ofNat (1 + m))`
#testOptimize [ "EqIntNegSuccNegOfNat_6" ] (norm-result: 1)
  ∀ (m : Nat), Int.negSucc 2 = Int.negSucc m ===> ∀ (m : Nat), 2 = m

-- ∀ (m : Nat), Int.negSucc 2 = Int.negSucc (m + 3) ===> False
#testOptimize [ "EqIntNegSuccNegOfNat_7" ] ∀ (m : Nat), Int.negSucc 2 = Int.negSucc (m + 3) ===> False

-- ∀ (m : Nat), -7 = Int.negSucc (m + 3) ===> ∀ (m : Nat), 3 = m
#testOptimize [ "EqIntNegSuccNegOfNat_8" ] (norm-result: 1)
  ∀ (m : Nat), (-7 : Int) = Int.negSucc (m + 3) ===> ∀ (m : Nat), 3 = m

-- ∀ (x : Int), Int.negSucc 2 = - x ===> ∀ (x : Int), Int.ofNat 3 = x
#testOptimize [ "EqIntNegSuccNegOfNat_9" ] (norm-result: 1)
  ∀ (x : Int), Int.negSucc 2 = - x ===> ∀ (x : Int), Int.ofNat 3 = x

-- ∀ (x y : Int), Int.negSucc 2 = - (x + y) ===> ∀ (x y : Int), Int.ofNat 3 = x + y
#testOptimize [ "EqIntNegSuccNegOfNat_10" ] (norm-result: 1)
  ∀ (x y : Int), Int.negSucc 2 = - (x + y) ===> ∀ (x y : Int), Int.ofNat 3 = Int.add x y

-- "xyz" = "xyz" ===> True
#testOptimize [ "EqStrConstructor_1" ] "xyz" = "xyz" ===> True

-- "xyz" = "zxyz" ===> False
#testOptimize [ "EqStrConstructor_2" ] "xyz" = "zxyz" ===> False

-- "xyz" = "xyza" ===> False
#testOptimize [ "EqStrConstructor_3" ] "xyz" = "xyzz" ===> False

-- ∀ (x : String), (x = "xyz") ===> ∀ (x : String), (x = "xyz")
-- NOTE: We here provide the internal representation to ensure that "xyz" is properly reduced to `Expr.lit (Literal.strVal "xyz")`
def eqStrConstructor_4 : Expr :=
  Lean.Expr.forallE `x
    (Lean.Expr.const `String [])
    (Lean.Expr.app
      (Lean.Expr.app
        (Lean.Expr.app (Lean.Expr.const `Eq [Lean.Level.succ (Lean.Level.zero)]) (Lean.Expr.const `String []))
        (Lean.Expr.lit (Lean.Literal.strVal "xyz")))
      (Lean.Expr.bvar 0))
    (Lean.BinderInfo.default)

elab "eqStrConstructor_4" : term => return eqStrConstructor_4

#testOptimize [ "EqStrConstructor_3" ] ∀ (x : String), x = "xyz" ===> eqStrConstructor_4


-- true = not a ===> false = a
#testOptimize [ "TrueEqNot_1" ] ∀ (a : Bool), true = not a ===> ∀ (a : Bool), false = a

-- true = (not (not a) ===> true = a
#testOptimize [ "TrueEqNot_2" ] ∀ (a : Bool), true = (not (not a)) ===> ∀ (a : Bool), true = a

-- true = (not (not (not a)) ===> false = a
#testOptimize [ "TrueEqNot_3" ] ∀ (a : Bool), true = (not (not (not a))) ===> ∀ (a : Bool), false = a

-- true = e ===> true = e
#testOptimize [ "TrueEqUnchanged_1" ] ∀ (a : Bool), true = a ===> ∀ (a : Bool), true = a

-- a = true ===> true = a
-- NOTE: reordering applied on operands
#testOptimize [ "TrueEqUnchanged_2" ] ∀ (a : Bool), a = true ===> ∀ (a : Bool), true = a


-- false = not a ===> true = a
#testOptimize [ "FalseEqNot_1" ] ∀ (a : Bool), false = not a ===> ∀ (a : Bool), true = a

-- false = (not (not a) ===> false = a
#testOptimize [ "FalseEqNot_2" ] ∀ (a : Bool), false = (not (not a)) ===> ∀ (a : Bool), false = a

-- false = (not (not (not a)) ===> true = a
#testOptimize [ "FalseEqNot_3" ] ∀ (a : Bool), false = (not (not (not a))) ===> ∀ (a : Bool), true = a

-- false = e ===> false = e
#testOptimize [ "FalseEqUnchanged_1" ] ∀ (a : Bool), false = a ===> ∀ (a : Bool), false = a

-- a = false ===> false = a
-- NOTE: reordering applied on operands
#testOptimize [ "FalseEqUnchanged_2" ] ∀ (a : Bool), a = false ===> ∀ (a : Bool), false = a

-- not a = not b ===> a = b
#testOptimize [ "NotEqNot_1" ] ∀ (a b : Bool), not a = not b ===> ∀ (a b : Bool), a = b

-- not a = not (not b) ===> not a = b
-- NOTE: reordering applied on operands
#testOptimize [ "NotEqNot_2" ] ∀ (a b : Bool), not a = not (not b) ===> ∀ (a b : Bool), b = not a

-- not a = not (not (not b)) ===> a = b
#testOptimize [ "NotEqNot_3" ] ∀ (a b : Bool), not a = not (not (not b)) ===> ∀ (a b : Bool), a = b

-- not (not a) = not (not b) ===> a = b
#testOptimize [ "NotEqNot_4" ] ∀ (a b : Bool), not (not a) = not (not b) ===> ∀ (a b : Bool), a = b


-- not (not (not a)) = not (not (not b)) ===> a = b
#testOptimize [ "NotEqNot_5" ] ∀ (a b : Bool), not (not (not a)) = not (not (not b)) ===> ∀ (a b : Bool), a = b

-- not (not (not a)) = b ===> not a = b
-- NOTE: reordering applied on operands
#testOptimize [ "NotEqNot_6" ] ∀ (a b : Bool), not (not (not a)) = b ===> ∀ (a b : Bool), b = not a

-- not a = b ===> not a = b
-- NOTE: reordering applied on operands
#testOptimize [ "NotEqUnchanged_1" ] ∀ (a b : Bool), not a = b ===> ∀ (a b : Bool), b = not a

-- a = not b ===> a = not b
#testOptimize [ "NotEqUnchanged_2" ] ∀ (a b : Bool), a = not b ===> ∀ (a b : Bool), a = not b


-- (¬ a) = ¬ b ===> a = b
#testOptimize [ "NeqEqNeg_1" ] ∀ (a b : Prop), (¬ a) = ¬ b ===> ∀ (a b : Prop), a = b

-- (¬ a) = ¬ (¬ b) ===> (¬ a) = b
-- NOTE: reordering applied on operands
#testOptimize [ "NegEqNeg_2" ] ∀ (a b : Prop), (¬ a) = ¬ (¬ b) ===> ∀ (a b : Prop), b = ¬ a

-- (¬ a) = ¬ (¬ (¬ b)) ===> a = b
#testOptimize [ "NegEqNeg_3" ] ∀ (a b : Prop), (¬ a) = ¬ (¬ (¬ b)) ===> ∀ (a b : Prop), a = b

-- (¬ (¬ a)) = ¬ (¬ b) ===> a = b
#testOptimize [ "NegEqNeg_4" ] ∀ (a b : Prop), (¬ (¬ a)) = ¬ (¬ b) ===> ∀ (a b : Prop), a = b

-- (¬ (¬ (¬ a))) = ¬ (¬ (¬ b)) ===> a = b
#testOptimize [ "NegEqNeg_5" ] ∀ (a b : Prop), (¬ (¬ (¬ a))) = ¬ (¬ (¬ b)) ===> ∀ (a b : Prop), a = b

-- (¬ (¬ (¬ a))) = b ===> ¬ a = b
-- NOTE: reordering applied on operands
#testOptimize [ "NegEqNeg_6" ] ∀ (a b : Prop), (¬ (¬ (¬ a))) = b ===> ∀ (a b : Prop), b = ¬ a

-- (¬ a) = b ===> (¬ a) = b
-- NOTE: reordering applied on operands
#testOptimize [ "NegEqUnchanged_1" ] ∀ (a b : Prop), (¬ a) = b ===> ∀ (a b : Prop), b = ¬ a

-- a = ¬ b ===> a = ¬ b
#testOptimize [ "NegEqUnchanged_2" ] ∀ (a b : Prop), a = ¬ b ===> ∀ (a b : Prop), a = ¬ b

-- ((∀ (x : Int), x > 10)) = (∀ (x : Int), x > 10) ===> True
#testOptimize [ "ForallEq_1" ] (∀ (x : Int), x > 10) = (∀ (x : Int), x > 10) ===> True

-- ((∀ (x : Int), x > 10)) = (∀ (z : Int), z > 10) ===> True
#testOptimize [ "ForallEq_2" ] (∀ (x : Int), x > 10) = (∀ (z : Int), z > 10) ===> True

-- (∀ (y x : Int), x > y) = (∀ (x y: Int), x < y) ===> True
#testOptimize [ "ForallEq_3" ] (∀ (y x : Int), x > y) = (∀ (x y : Int), x < y) ===> True

-- (∀ (x y : Int), x > y) = (∀ (x y: Int), x < y) ===>
-- (∀ (x y : Int), y < x) = (∀ (x y : Int), x < y)
#testOptimize [ "ForallEq_4" ] (∀ (x y : Int), x > y) = (∀ (x y : Int), x < y) ===>
                               (∀ (x y : Int), y < x) = (∀ (x y : Int), x < y)

-- (∀ (y x : Int), x > y) = (∀ (x y: Int), x > y) ===>
-- (∀ (y x : Int), y < x) = (∀ (x y: Int), y < x)
#testOptimize [ "ForallEq_5" ] (∀ (y x : Int), x > y) = (∀ (x y : Int), x > y) ===>
                               (∀ (x y : Int), y < x) = (∀ (y x : Int), y < x)

-- (∀ (x : Int), fun (h : Int) => x > 10 = fun (h : Int) => x > 10) ===> True
#testOptimize [ "LambdaEq_1" ] ∀ (x : Int), (fun (_h : Int) => x > 10) = (fun (_h : Int) => x > 10) ===> True

-- (∀ (x : Int), fun (h1 : Int) => x > 10 = fun (h2 : Int) => x > 10) ===> True
-- NOTE: beq on Forall ignores quantifier name
#testOptimize [ "LambdaEq_2" ] (∀ (x : Int), fun (_h1 : Int) => x > 10 = fun (_h2 : Int) => x > 10) ===> True

-- (∀ (x : Int), fun y => x > x = fun z => x > x) ===> True
#testOptimize [ "LambdaEq_3" ] ∀ (x : Int), (fun (y : Int) => x > y) = (fun z => x > z) ===> True


/-! Test cases for simplification rule `e1 = e2 ==> False (if isNotRelNumOf e1 e2 ∨ isNotRelNumOf e2 e1)`,
    i.e., `(N < a) = (a < "N + 1") ==> False` (with Type(a) ∈ [Nat, Int]): the two literal bounds are
    complementary (`a < "N + 1"` is the normal form of `¬ (N < a)`). On `Nat`, `a < 1` is normalized
    to `0 = a`, hence the case `N = 0` is `(0 < a) = (0 = a) ==> False`. -/

-- (5 < a) = (a < 6) ===> False (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_1" ] ∀ (a : Nat), (5 < a) = (a < 6) ===> False

-- (a < 6) = (5 < a) ===> False (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_2" ] ∀ (a : Nat), (a < 6) = (5 < a) ===> False

-- (1 < a) = (a < 2) ===> False (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_3" ] ∀ (a : Nat), (1 < a) = (a < 2) ===> False

-- (5 < a + b) = (a + b < 6) ===> False (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_4" ] ∀ (a b : Nat), (5 < a + b) = (a + b < 6) ===> False

-- (5 < a) = (a < 6) ===> False (with Type(a) = Int)
#testOptimize [ "EqNotRelNum_5" ] ∀ (a : Int), (5 < a) = (a < 6) ===> False

-- (a < 6) = (5 < a) ===> False (with Type(a) = Int)
#testOptimize [ "EqNotRelNum_6" ] ∀ (a : Int), (a < 6) = (5 < a) ===> False

-- (-1 < a) = (a < 0) ===> False (with Type(a) = Int)
#testOptimize [ "EqNotRelNum_7" ] ∀ (a : Int), (-1 < a) = (a < 0) ===> False

-- (-6 < a) = (a < -5) ===> False (with Type(a) = Int)
#testOptimize [ "EqNotRelNum_8" ] ∀ (a : Int), (-6 < a) = (a < -5) ===> False

-- (0 < a) = (a < 1) ===> False (with Type(a) = Int)
#testOptimize [ "EqNotRelNum_9" ] ∀ (a : Int), (0 < a) = (a < 1) ===> False

-- (5 < a) = (a ≤ 5) ===> False (with Type(a) = Nat)
-- NOTE: `a ≤ 5` is normalized to `a < 6` beforehand
#testOptimize [ "EqNotRelNum_10" ] ∀ (a : Nat), (5 < a) = (a ≤ 5) ===> False

-- (5 ≤ a) = (a < 5) ===> False (with Type(a) = Nat)
-- NOTE: `5 ≤ a` is normalized to `4 < a` beforehand
#testOptimize [ "EqNotRelNum_11" ] ∀ (a : Nat), (5 ≤ a) = (a < 5) ===> False

-- (5 < 2 + a) = (2 + a < 6) ===> False (with Type(a) = Nat)
-- NOTE: the operands are normalized to `3 < a` and `a < 4` beforehand
#testOptimize [ "EqNotRelNum_12" ] ∀ (a : Nat), (5 < 2 + a) = (2 + a < 6) ===> False

-- (a ≥ 6) = (a ≤ 5) ===> False (with Type(a) = Int)
#testOptimize [ "EqNotRelNum_13" ] ∀ (a : Int), (a ≥ 6) = (a ≤ 5) ===> False

-- ((5 < a) = (a < 6)) = False ===> True (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_14" ] ∀ (a : Nat), ((5 < a) = (a < 6)) = False ===> True

-- (0 < a) = (a < 1) ===> False (with Type(a) = Nat)
-- NOTE: `a < 1` is normalized to `0 = a` beforehand
#testOptimize [ "EqNotRelNum_15" ] ∀ (a : Nat), (0 < a) = (a < 1) ===> False

-- (0 < a) = (0 = a) ===> False (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_16" ] ∀ (a : Nat), (0 < a) = (0 = a) ===> False

-- (0 = a) = (0 < a) ===> False (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_17" ] ∀ (a : Nat), (0 = a) = (0 < a) ===> False

-- (a ≠ 0) = (a = 0) ===> False (with Type(a) = Nat)
-- NOTE: `a ≠ 0` is normalized to `0 < a` and `a = 0` to `0 = a` beforehand
#testOptimize [ "EqNotRelNum_18" ] ∀ (a : Nat), (a ≠ 0) = (a = 0) ===> False

-- (0 < a + b) = (0 = a + b) ===> False (with Type(a) = Nat)
#testOptimize [ "EqNotRelNum_19" ] ∀ (a b : Nat), (0 < a + b) = (0 = a + b) ===> False


/-! Test cases for simplification rule `(a < b) = ¬ (a = b) ==> ¬ (b < a)` (with Type(a) ∈ [Nat, Int]):
    both sides agree unless `b < a`. The rule triggers a restart so that `¬ (b < a)` is normalized
    in turn (e.g., when a bound is a literal). -/

-- (a < b) = ¬ (a = b) ===> ¬ (b < a) (with Type(a) = Nat)
#testOptimize [ "EqRelNum_1" ] ∀ (a b : Nat), (a < b) = ¬ (a = b) ===> ∀ (a b : Nat), ¬ (b < a)

-- (¬ (a = b)) = (a < b) ===> ¬ (b < a) (with Type(a) = Nat)
#testOptimize [ "EqRelNum_2" ] ∀ (a b : Nat), (¬ (a = b)) = (a < b) ===> ∀ (a b : Nat), ¬ (b < a)

-- (a < b) = ¬ (b = a) ===> ¬ (b < a) (with Type(a) = Int)
#testOptimize [ "EqRelNum_3" ] ∀ (a b : Int), (a < b) = ¬ (b = a) ===> ∀ (a b : Int), ¬ (b < a)

-- (a < b) = (a ≠ b) ===> ¬ (b < a) (with Type(a) = Int)
#testOptimize [ "EqRelNum_4" ] ∀ (a b : Int), (a < b) = (a ≠ b) ===> ∀ (a b : Int), ¬ (b < a)

-- ((a < b) = ¬ (a = b)) = ¬ (b < a) ===> True (with Type(a) = Nat)
#testOptimize [ "EqRelNum_5" ] ∀ (a b : Nat), ((a < b) = ¬ (a = b)) = ¬ (b < a) ===> True

-- ¬ ((a < b) = ¬ (a = b)) ===> b < a (with Type(a) = Nat)
#testOptimize [ "EqRelNum_6" ] ∀ (a b : Nat), ¬ ((a < b) = ¬ (a = b)) ===> ∀ (a b : Nat), b < a

-- a ≤ b → (a < b) = ¬ (a = b) ===> True (with Type(a) = Nat)
-- NOTE: `a ≤ b` is normalized to `¬ (b < a)`, which is the normalized conclusion
#testOptimize [ "EqRelNum_7" ] ∀ (a b : Nat), a ≤ b → (a < b) = ¬ (a = b) ===> True

-- a < b → (a < b) = ¬ (a = b) ===> True (with Type(a) = Nat)
-- NOTE: `¬ (b < a)` is derived from the hypothesis `a < b`
#testOptimize [ "EqRelNum_8" ] ∀ (a b : Nat), a < b → (a < b) = ¬ (a = b) ===> True

-- b < a → (a < b) = (a ≠ b) ===> ¬ (b < a) (with Type(a) = Nat)
-- NOTE: the conclusion is `False` under the hypothesis, and `b < a → False` is normalized to `¬ (b < a)`
#testOptimize [ "EqRelNum_9" ] ∀ (a b : Nat), b < a → (a < b) = (a ≠ b) ===> ∀ (a b : Nat), ¬ (b < a)

-- (5 < a) = ¬ (5 = a) ===> 4 < a (with Type(a) = Nat)
-- restart: `¬ (a < 5)` is normalized to `4 < a`
#testOptimize [ "EqRelNum_10" ] (norm-result: 1) ∀ (a : Nat), (5 < a) = ¬ (5 = a) ===> ∀ (a : Nat), 4 < a

-- (a < 5) = ¬ (a = 5) ===> a < 6 (with Type(a) = Nat)
-- restart: `¬ (5 < a)` is normalized to `a < 6`
#testOptimize [ "EqRelNum_11" ] (norm-result: 1) ∀ (a : Nat), (a < 5) = ¬ (a = 5) ===> ∀ (a : Nat), a < 6

-- (0 < a) = (a ≠ 0) ===> -1 < a (with Type(a) = Int)
-- restart: `¬ (a < 0)` is normalized to `-1 < a`
#testOptimize [ "EqRelNum_12" ] (norm-result: 1) ∀ (a : Int), (0 < a) = (a ≠ 0) ===> ∀ (a : Int), Int.negSucc 0 < a

-- (a < -3) = ¬ (-3 = a) ===> a < -2 (with Type(a) = Int)
-- restart: `¬ (-3 < a)` is normalized to `a < -2`
#testOptimize [ "EqRelNum_13" ] (norm-result: 1) ∀ (a : Int), (a < -3) = ¬ (-3 = a) ===> ∀ (a : Int), a < Int.negSucc 1

-- (a + 1 < b) = ¬ (a + 1 = b) ===> a < b (with Type(a) = Nat)
-- restart: `¬ (b < 1 + a)` is normalized to `¬ (¬ (a < b))` (see rule `a < 1 + b ==> ¬ (b < a)`) and then to `a < b`
#testOptimize [ "EqRelNum_14" ] ∀ (a b : Nat), (a + 1 < b) = ¬ (a + 1 = b) ===> ∀ (a b : Nat), a < b

-- (0 < a) = ¬ (0 = a) ===> True (with Type(a) = Nat)
-- NOTE: `¬ (0 = a)` is normalized to `0 < a` beforehand, hence both operands are equal
#testOptimize [ "EqRelNum_15" ] ∀ (a : Nat), (0 < a) = ¬ (0 = a) ===> True


/-! Test cases to ensure that the following simplification rules are not applied wrongly:
     - `(N < a) = (a < "N + 1") ==> False` (with Type(a) ∈ [Nat, Int])
     - `(a < b) = ¬ (a = b) ==> ¬ (b < a)` (with Type(a) ∈ [Nat, Int])
-/

-- (5 < a) = (a < 7) ===> (a < 7) = (5 < a) (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "EqNotRelNumUnchanged_1" ] (norm-result: 1)
  ∀ (a : Nat), (5 < a) = (a < 7) ===> ∀ (a : Nat), (a < 7) = (5 < a)

-- (6 < a) = (a < 5) ===> (a < 5) = (6 < a) (with Type(a) = Nat)
-- NOTE: the bounds are not complementary (both propositions are false for `a = 5` and `a = 6`)
#testOptimize [ "EqNotRelNumUnchanged_2" ] (norm-result: 1)
  ∀ (a : Nat), (6 < a) = (a < 5) ===> ∀ (a : Nat), (a < 5) = (6 < a)

-- (5 < a) = (b < 6) ===> (b < 6) = (5 < a) (with Type(a) = Type(b) = Nat)
#testOptimize [ "EqNotRelNumUnchanged_3" ] (norm-result: 1)
  ∀ (a b : Nat), (5 < a) = (b < 6) ===> ∀ (a b : Nat), (b < 6) = (5 < a)

-- (5 < a) = (a < 7) ===> (a < 7) = (5 < a) (with Type(a) = Int)
#testOptimize [ "EqNotRelNumUnchanged_4" ] (norm-result: 1)
  ∀ (a : Int), (5 < a) = (a < 7) ===> ∀ (a : Int), (a < Int.ofNat 7) = (Int.ofNat 5 < a)

-- (6 < a) = (a < 5) ===> (a < 5) = (6 < a) (with Type(a) = Int)
#testOptimize [ "EqNotRelNumUnchanged_5" ] (norm-result: 1)
  ∀ (a : Int), (6 < a) = (a < 5) ===> ∀ (a : Int), (a < Int.ofNat 5) = (Int.ofNat 6 < a)

-- (a < b) = (b < a + 1) ===> False (with Type(a) = Nat)
-- NOTE: the rule requires literal bounds; here `b < 1 + a` is normalized to `¬ (a < b)` beforehand
--       (see rule `a < 1 + b ==> ¬ (b < a)`) and `e = ¬ e ==> False` applies instead
#testOptimize [ "EqNotRelNumUnchanged_6" ] ∀ (a b : Nat), (a < b) = (b < a + 1) ===> False

-- (0 < a) = (1 = a) ===> (1 = a) = (0 < a) (with Type(a) = Nat)
-- NOTE: the `N = 0` case requires the equality `0 = a`
#testOptimize [ "EqNotRelNumUnchanged_7" ] (norm-result: 1)
  ∀ (a : Nat), (0 < a) = (1 = a) ===> ∀ (a : Nat), (1 = a) = (0 < a)

-- (0 < a) = (0 = a) ===> (0 = a) = (0 < a) (with Type(a) = Int)
-- NOTE: the `N = 0` case only applies to `Nat` (`0 = a` and `0 < a` are not complementary on `Int`)
#testOptimize [ "EqNotRelNumUnchanged_12" ] (norm-result: 1)
  ∀ (a : Int), (0 < a) = (0 = a) ===> ∀ (a : Int), (Int.ofNat 0 = a) = (Int.ofNat 0 < a)

-- (a < b) = ¬ (a = c) ===> (¬ (a = c)) = (a < b) (with Type(a) = Nat)
-- NOTE: reordering applied on commutative operators
#testOptimize [ "EqNotRelNumUnchanged_8" ] ∀ (a b c : Nat), (a < b) = ¬ (a = c) ===> ∀ (a b c : Nat), (¬ (a = c)) = (a < b)

-- (a < b) = ¬ (b < a) ===> (¬ (b < a)) = (a < b) (with Type(a) = Nat)
#testOptimize [ "EqNotRelNumUnchanged_9" ] ∀ (a b : Nat), (a < b) = ¬ (b < a) ===> ∀ (a b : Nat), (¬ (b < a)) = (a < b)

-- (x < y) = ¬ (x = y) ===> (x < y) = ¬ (x = y) (with Type(x) = Type(y) = α)
#testOptimize [ "EqNotRelNumUnchanged_10" ]
  ∀ (α : Type) [LT α] (x y : α), (x < y) = ¬ (x = y) ===> ∀ (α : Type) [LT α] (x y : α), (¬ (x = y)) = (x < y)

-- (s < t) = ¬ (s = t) ===> (s < t) = ¬ (s = t) (with Type(s) = Type(t) = String)
#testOptimize [ "EqNotRelNumUnchanged_11" ] ∀ (s t : String), (s < t) = ¬ (s = t) ===> ∀ (s t : String), (¬ (s = t)) = (s < t)

end Test.OptimizeEq
