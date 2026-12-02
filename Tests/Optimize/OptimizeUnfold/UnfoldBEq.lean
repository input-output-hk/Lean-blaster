import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Tests.UnfoldBEq

/-! ## Test objectives to validate `BEq.beq unfolding -/

/-! Test cases to validate unfolding of `BEq.beq only when reduced to a constant value or via rewriting. -/

-- ∀ (a : Bool), true == a ===> ∀ (a : Bool), true = a
#testOptimize [ "UnfoldBEq_1", proof ] ∀ (a : Bool), true == a ===> ∀ (a : Bool), true = a

-- ∀ (a : Bool), false == a ===> ∀ (a : Bool), false = a
#testOptimize [ "UnfoldBEq_2", proof ] ∀ (a : Bool), false == a ===> ∀ (a : Bool), false = a

-- ∀ (a : Bool), true != a ===> ∀ (a : Bool), true = a
#testOptimize [ "UnfoldBEq_3", proof ] ∀ (a : Bool), true != a ===> ∀ (a : Bool), false = a

-- ∀ (a : Bool), false != a ===> ∀ (a : Bool), true = a
#testOptimize [ "UnfoldBEq_4", proof ] ∀ (a : Bool), false != a ===> ∀ (a : Bool), true = a

-- true != true ===> false
#testOptimize [ "UnfoldBEq_5", proof ] true != true ===> false

-- true != false ===> true
#testOptimize [ "UnfoldBEq_6", proof ] true != false ===> true

-- ∀ (a : Bool), a == a ===> True
#testOptimize [ "UnfoldBEq_7", proof ] ∀ (a : Bool), a == a ===> True

-- ∀ (a : Bool), a != a ===> False
#testOptimize [ "UnfoldBEq_8", proof ] ∀ (a : Bool), a != a ===> False

-- (10 : Int) == 10 ===> true
#testOptimize [ "UnfoldBEq_9", proof ] (10 : Int) == 10 ===> true

-- (10 : Int) != 10 ===> false
#testOptimize [ "UnfoldBEq_10", proof ] (10 : Int) != 10 ===> false

-- (10 : Int) == 20 ===> false
#testOptimize [ "UnfoldBEq_11", proof ] (10 : Int) == 20 ===> false

-- (10 : Int) != 20 ===> true
#testOptimize [ "UnfoldBEq_12", proof ] (10 : Int) != 20 ===> true

-- ∀ (x : Int), x == x ===> True
#testOptimize [ "UnfoldBEq_13", proof ] ∀ (x : Int), x == x ===> True

-- ∀ (x : Int), x != x ===> False
#testOptimize [ "UnfoldBEq_14", proof ] ∀ (x : Int), x != x ===> False

-- (10 : Nat) == 10 ===> true
#testOptimize [ "UnfoldBEq_15", proof ] (10 : Nat) == 10 ===> true

-- (10 : Nat) != 10 ===> false
#testOptimize [ "UnfoldBEq_16", proof ] (10 : Nat) != 10 ===> false

-- (10 : Nat) == 20 ===> false
#testOptimize [ "UnfoldBEq_17", proof ] (10 : Nat) == 20 ===> false

-- (10 : Nat) != 20 ===> True
#testOptimize [ "UnfoldBEq_18", proof ] (10 : Nat) != 20 ===> true

-- ∀ (x : Nat), x == x ===> True
#testOptimize [ "UnfoldBEq_19", proof ] ∀ (x : Nat), x == x ===> True

-- ∀ (x : Nat), x != x ===> False
#testOptimize [ "UnfoldBEq_20", proof ] ∀ (x : Nat), x != x ===> False

-- (List.nil : List Nat) == List.nil ===> true
#testOptimize [ "UnfoldBEq_21", proof ] (List.nil : List Nat) == List.nil ===> true

-- (List.nil : List Nat) != List.nil ===> false
#testOptimize [ "UnfoldBEq_22", proof ] (List.nil : List Nat) != List.nil ===> false

variable (a : Nat)
variable (b : Nat)
variable (c : Nat)

-- (List.nil : List Nat) == [a, b, c] ===> false
#testOptimize [ "UnfoldBEq_23", proof ] (List.nil : List Nat) == [a, b, c] ===> false

-- (List.nil : List Nat) != [a, b, c] ===> true
#testOptimize [ "UnfoldBEq_24", proof ] (List.nil : List Nat) != [a, b, c] ===> true

-- ∀ (α : Type), [BEq α] → (List.nil : List α) == List.nil ===> True
#testOptimize [ "UnfoldBEq_25", proof ] ∀ (α : Type), [BEq α] → (List.nil : List α) == List.nil ===> True

-- ∀ (α : Type), [BEq α] → (List.nil : List α) != List.nil ===> False
#testOptimize [ "UnfoldBEq_26" ] ∀ (α : Type), [BEq α] → (List.nil : List α) != List.nil ===> False

-- ∀ (α : Type) (x y z : α), [BEq α] → List.nil == [x, y, z] ===> False
#testOptimize [ "UnfoldBEq_27" ] ∀ (α : Type) (x y z : α), [BEq α] → List.nil == [x, y, z] ===> False

-- ∀ (α : Type) (x y z : α), [BEq α] → List.nil != [x, y, z] ===> True
#testOptimize [ "UnfoldBEq_28", proof ] ∀ (α : Type) (x y z : α), [BEq α] → List.nil != [x, y, z] ===> True

-- "xyz" == "xyz" ===> true
#testOptimize [ "UnfoldBEq_29", proof ] "xyz" == "xyz" ===> true

-- "xyz" != "xyz" ===> false
#testOptimize [ "UnfoldBEq_30", proof ] "xyz" != "xyz" ===> false

-- "xyz" == "xyzzzz" ===> false
#testOptimize [ "UnfoldBEq_31", proof ] "xyz" == "xyzzzz" ===> false

-- "xyz" != "xyzzzz" ===> true
#testOptimize [ "UnfoldBEq_31b", proof ] "xyz" != "xyzzzz" ===> true

-- ∀ (s : String), s == s ===> True
#testOptimize [ "UnfoldBEq_32", proof ] ∀ (s : String), s == s ===> True

-- ∀ (s : String), s != s ===> False
#testOptimize [ "UnfoldBEq_33", proof ] ∀ (s : String), s != s ===> False



/-! Test cases to validate when `BEq.beq` must be unfolded (i.e., for user defined types) -/

-- ∀ (α : Type) (x y : List α), [BEq α] → x == y ===> ∀ (α : Type) (x y : List α), [BEq α] → true = (List.beq x y)
#testOptimize [ "UnfoldNonOpaqueBEq_1", proof ] ∀ (α : Type) (x y : List α), [BEq α] → x == y ===>
                                        ∀ (α : Type) (x y : List α), [BEq α] → true = (List.beq x y)

-- ∀ (α : Type) (x y : List α), [BEq α] → x != y ===> ∀ (α : Type) (x y : List α), [BEq α] → false = List.beq x y
#testOptimize [ "UnfoldNonOpaqueBEq_2", proof ] ∀ (α : Type) (x y : List α), [BEq α] → x != y ===>
                                        ∀ (α : Type) (x y : List α), [BEq α] → false = List.beq x y

inductive Color where
  | transparent : Color
  | red : Color → Color
  | blue : Color → Color
  | yellow : Color → Color
 deriving Repr

def color_beq (x : Color) (y : Color) : Bool :=
  match x, y with
  | Color.transparent, Color.transparent => true
  | Color.red c1, Color.red c2 => color_beq c1 c2
  | _, _ => false

-- providing a BEq instance not satisfying refl, symm and trans properties
instance instBEqColor : BEq Color where
  beq a b := color_beq a b

-- ∀ (x y : Color), x == y ===> ∀ (x y : Color), true = color_beq x y
#testOptimize [ "UnfoldNonOpaqueBEq_3", proof ] ∀ (x y : Color), x == y ===> ∀ (x y : Color), true = color_beq x y

-- ∀ (x y : Color), x != y ===> ∀ (x y : Color), false = color_beq x y
#testOptimize [ "UnfoldNonOpaqueBEq_4", proof ] ∀ (x y : Color), x != y ===> ∀ (x y : Color), false = color_beq x y


/-! Test cases to validate when `BEq.beq must not be unfolded -/

-- ∀ (a b : Bool), a == b ===> ∀ (a b : Bool), a = b
-- NOTE: `true = (a == b)` is reduced to `a = b`
#testOptimize [ "BEqNotUnfolded_1", proof ] ∀ (a b : Bool), a == b ===> ∀ (a b : Bool), a = b

-- ∀ (a b : Bool), a != b ===> ∀ (a b : Bool), ¬ (a = b)
-- NOTE: `false = (a == b)` is reduced to `¬ (a = b)`
#testOptimize [ "BEqNotUnfolded_2", proof ] ∀ (a b : Bool), a != b ===> ∀ (a b : Bool), ¬ a = b

-- ∀ (x y : Int), x == y ===> ∀ (x y : Int), x = y
-- NOTE: `true = (a == b)` is reduced to `a = b`
#testOptimize [ "BEqNotUnfolded_3", proof ] ∀ (x y : Int), x == y ===> ∀ (x y : Int), x = y

-- ∀ (x y : Int), x != y ===> ∀ (a : Bool), ¬ (x = y)
-- NOTE: `false = (a == b)` is reduced to `¬ (a = b)`
#testOptimize [ "BEqNotUnfolded_4", proof ] ∀ (x y : Int), x != y ===> ∀ (x y : Int), ¬ (x = y)

-- ∀ (x y : Nat), x == y ===> ∀ (x y : Nat), x = y
-- NOTE: `true = (a == b)` is reduced to `a = b`
#testOptimize [ "BEqNotUnfolded_5", proof ] ∀ (x y : Nat), x == y ===> ∀ (x y : Nat), x = y

-- ∀ (x y : Nat), x != y ===> ∀ (a : Bool), ¬ (x = y)
-- NOTE: `false = (a == b)` is reduced to `¬ (a = b)`
#testOptimize [ "BEqNotUnfolded_6", proof ] ∀ (x y : Nat), x != y ===> ∀ (x y : Nat), ¬ (x = y)

-- ∀ (α : Type) (x y : α), [BEq α] → x == y ===> ∀ (α : Type) (x y : α), [BEq α] → true = (x == y)
-- NOTE : type class constraint case
#testOptimize [ "BEqNotUnfolded_7", proof ] ∀ (α : Type) (x y : α), [BEq α] → x == y ===>
                                     ∀ (α : Type) (x y : α), [BEq α] → true = (x == y)

-- ∀ (α : Type) (x y : α), [BEq α] → x != y ===> ∀ (α : Type) (x y : α), [BEq α] → false = (x == y)
-- NOTE : type class constraint case
#testOptimize [ "BEqNotUnfolded_8", proof ] ∀ (α : Type) (x y : α), [BEq α] → x != y ===>
                                     ∀ (α : Type) (x y : α), [BEq α] → false = (x == y)

-- ∀ (s t : String), s == t ===> ∀ (s t : String), s = t
-- NOTE: `true = (a == b)` is reduced to `a = b`
#testOptimize [ "BEqNotUnfolded_9", proof ] ∀ (s t : String), s == t ===> ∀ (s t : String), s = t

-- ∀ (s t : String), s != t ===> ∀ (s t : String), ¬ (s = t)
-- NOTE: `false = (a == b)` is reduced to `¬ (a = b)`
#testOptimize [ "BEqNotUnfolded_10", proof ] ∀ (s t : String), s != t ===> ∀ (s t : String), ¬ (s = t)

structure PairBool where (a : Nat) (b : Bool) deriving BEq

-- ∀ (p q : PairBool × Nat) (x : Nat × Nat), (p == q) = (p == q) ∧ (x == x) = true ===> True
-- NOTE: `BEq` kept on `Nat × Nat` and unfolded on `PairBool × Nat`, through the same instance
#testOptimize [ "BEqNotUnfolded_11", proof ]
  ∀ (p q : PairBool × Nat) (x : Nat × Nat), (p == q) = (p == q) ∧ (x == x) = true ===> True

-- ∀ (xs : List Nat),
--   (∀ (α : Type) [BEq α] (ys : List α), (ys == ys) = (ys == ys)) ∧ (xs == xs) = true ===> True
-- NOTE: `BEq` kept on `List Nat` and unfolded on `List α` below the binder `α`
#testOptimize [ "BEqNotUnfolded_12", proof ]
  ∀ (xs : List Nat), (∀ (α : Type) [BEq α] (ys : List α), (ys == ys) = (ys == ys)) ∧
    (xs == xs) = true ===> True

inductive Tri where | r | g | b
def triEqB : Tri → Tri → Bool
  | .r, .r => true | .g, .g => true | .b, .b => true | _, _ => false
instance instBEqTri : BEq Tri := ⟨triEqB⟩
instance : LawfulBEq Tri where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl := by intro a; cases a <;> rfl
def triBEq2 : BEq Tri := ⟨fun a b => triEqB a b⟩

-- ∀ (p q x : Tri),
--   (@BEq.beq Tri triBEq2 p q) = (@BEq.beq Tri triBEq2 p q) ∧ (x == x) = true ===> True
-- NOTE: lawful `BEq` on `Tri` kept and another `BEq` instance on `Tri` unfolded
#testOptimize [ "BEqNotUnfolded_13", proof ]
  ∀ (p q x : Tri), (@BEq.beq Tri triBEq2 p q) = (@BEq.beq Tri triBEq2 p q) ∧ (x == x) = true
  ===> True


end Tests.UnfoldBEq
