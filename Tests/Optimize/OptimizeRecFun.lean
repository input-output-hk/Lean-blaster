import Lean
import Tests.Utils

open Lean Elab Command Term Meta

namespace Tests.RecFun

/-! ## Test objectives to validate the normalization of recursive functions. -/


/-! Test cases to validate recursive function normalization. -/

def powerN (a : Int) (n : Nat) : Int :=
  match n with
  | Nat.zero => 1
  | Nat.succ n' => a * powerN a n'

-- ∀ (x : Int) (n : Nat), powerN x n = Int.pow x n ===> True
-- NOTE: Equivalence detection with opaque function
#testOptimize [ "NormRecFun_1", proof ] ∀ (x : Int) (n : Nat), powerN x n = Int.pow x n ===> True


-- ∀ (x : Int) (n : Nat), x ^ n = powerN x n ===> True
-- NOTE: Equivalence detection with opaque function
#testOptimize [ "NormRecFun_2", proof ] ∀ (x : Int) (n : Nat), x ^ n = powerN x n ===> True

def addNat (a : Nat) (b : Nat) : Nat :=
 match a, b with
 | _, Nat.zero => a
 | _, Nat.succ b => Nat.succ (addNat a b)

-- ∀ (x y : Nat), addNat x y = x + y ===> True
-- NOTE: Equivalence detection with opaque function
#testOptimize [ "NormRecFun_3", proof ] ∀ (x y : Nat), addNat x y = x + y ===> True

-- ∀ (x y : Nat), x + y = addNat x y = ===> True
-- NOTE: Equivalence detection with opaque function
#testOptimize [ "NormRecFun_4", proof ] ∀ (x y : Nat), x + y = addNat x y ===> True


def listNatBeq (xs : List Nat) (ys : List Nat) : Bool :=
 match xs, ys with
 | [], [] => true
 | x :: xs, y :: ys => listNatBeq xs ys && y == x
 | _, _ => false

-- ∀ (xs ys : List Nat), (List.beq xs ys) = listNatBeq xs ys ===> True
-- NOTE: Equivalence detection between polymorphic and non-polymorphic function
-- NOTE: Also validates structural equivalence on match expresssions.
#testOptimize [ "NormRecFun_5", proof ] ∀ (xs ys : List Nat), (List.beq xs ys) = listNatBeq xs ys ===> True


-- ∀ (xs ys : List Nat), listNatBeq xs ys = (xs == ys) ===> True
-- NOTE: Equivalence detection between polymorphic and non-polymorphic function.
-- NOTE: Also validates structural equivalence on match expresssions.
#testOptimize [ "NormRecFun_6", proof ] ∀ (xs ys : List Nat), listNatBeq xs ys = (xs == ys) ===> True


def listPolyBeq [BEq α] (xs : List α) (ys : List α) : Bool :=
 match xs, ys with
 | [], [] => true
 | x :: xs, y :: ys => listPolyBeq xs ys && x == y
 | _, _ => false


-- ∀ (α : Type) (xs ys : List α), [BEq α] → (List.beq xs ys) = listPolyBeq xs ys ===> True
-- NOTE: Equivalence detection between two polymorphic functions
#testOptimize [ "NormRecFun_7", proof ]
  ∀ (α : Type) (xs ys : List α), [BEq α] → (List.beq xs ys) = listPolyBeq xs ys ===> True

-- ∀ (α : Type) (xs ys : List α), [BEq α] → listPolyBeq xs ys = (xs == ys) ===> True
-- NOTE: Equivalence detection between two polymorphic functions
#testOptimize [ "NormRecFun_8", proof ]
  ∀ (α : Type) (xs ys : List α), [BEq α] → listPolyBeq xs ys = (xs == ys) ===> True

-- ∀ (xs ys : List Nat), listPolyBeq xs ys = (xs == ys) ===> True
-- NOTE: Equivalence between two instantiated polymorphic functions
#testOptimize [ "NormRecFun_9", proof ] ∀ (xs ys : List Nat), listPolyBeq xs ys = (xs == ys) ===> True


-- ∀ (a b : List Int) (c d : List Nat), (listPolyBeq a b) = (listPolyBeq c d) → (a == b) = (c == d) ===> True
-- NOTE: Equivalence between two instantiated polymorphic functions resulting to same expression.
#testOptimize [ "NormRecFun_10", proof ]
  ∀ (a b : List Int) (c d : List Nat), (listPolyBeq a b) = (listPolyBeq c d) → (a == b) = (c == d) ===> True


def addAlias (x : Nat) (y : Nat) : Nat := addNat x y

def mulNat (x : Nat) (y : Nat) : Nat :=
 match x, y with
 | _, Nat.zero => 0
 | _, Nat.succ b => addAlias x (mulNat x b) -- commutativity detected when addNat is replaced with Nat.add

def mulAlias := mulNat

def powerNat (a : Nat) (n : Nat) : Nat :=
  match n with
  | Nat.zero => 1
  | Nat.succ n' => mulAlias a (powerNat a n') -- commutativity detected when mulNat is replaced with Nat.mul


-- ∀ (x y : Nat), powerNat x y = Nat.pow x y ===> True
-- NOTE: Equivalence detection between nested opaque functions (i.e., here 3 nested level)
-- NOTE: Also ensures that non-recursive function are inlined.
#testOptimize [ "NormRecFun_11", proof ] ∀ (x y : Nat), powerNat x y = Nat.pow x y ===> True

-- ∀ (x y : Nat), x ^ y = powerNat x y ===> True
-- NOTE: Equivalence detection between nested opaque function (i.e., here 3 nested level)
-- NOTE: Also ensures that non-recursive function are inlined.
#testOptimize [ "NormRecFun_12", proof ] ∀ (x y : Nat), x ^ y = powerNat x y ===> True


-- ∀ (x y : Nat), powerNat y x + Nat.pow x y = Nat.pow y x + powerNat x y ===> True
-- NOTE: Equivalence detection between nested opaque function (i.e., here 3 nested level)
-- NOTE: Also ensures that structural equivalence is properly performed when
-- a recursive function is referenced more than once (i.e., proper use of instance cache)
#testOptimize [ "NormRecFun_13", proof ]
  ∀ (x y : Nat), powerNat y x + Nat.pow x y = Nat.pow y x + powerNat x y ===> True

-- ∀ (x y : Nat), if x < y then powerNat y x else powerNat x y < Nat.pow x y ===>
-- ∀ (x y : Nat),
--  (Blaster.dite'
--    (x < y)
--    (fun _h : x < y => Nat.pow y x)
--    (fun _h : ¬ (x < y) => Nat.pow x y)) < Nat.pow x y
-- NOTE: Equivalence detection between nested opaque function (i.e., here 3 nested level)
-- NOTE: Also ensures that structural equivalence is properly performed when
-- a recursive function is referenced more than once (i.e., proper use of instance cache)
#testOptimize [ "NormRecFun_14", proof ]
  ∀ (x y : Nat), (if x < y then powerNat y x else powerNat x y) < Nat.pow x y ===>
  ∀ (x y : Nat),
    (Blaster.dite'
      (x < y)
      (fun _h : x < y => Nat.pow y x)
      (fun _h : ¬ (x < y) => Nat.pow x y)) < Nat.pow x y

def eqNat (a : Nat) (b : Nat) : Bool :=
  match a, b with
  | Nat.zero, Nat.zero   => true
  | Nat.zero, Nat.succ _ => false
  | Nat.succ _, Nat.zero   => false
  | Nat.succ n, Nat.succ m => eqNat n m

-- ∀ (x y : Nat), Nat.beq x y = eqNat x y ===> True
-- NOTE: Equivalence detection with opaque function
-- NOTE: Also verify effect of normalization performed on Nat.beq in recursive definition,
-- i.e., `Nat.beq x y ===> x == y`
#testOptimize [ "NormRecFun_15", proof ] ∀ (x y : Nat), Nat.beq x y = eqNat x y ===> True


-- ∀ (c : Bool) (x y : Nat), if c then Nat.beq x y else eqNat y x ===>
-- ∀ (x y : Nat), x = y
-- NOTE: Equivalence detection with opaque function
-- NOTE: Also verify effect of normalization performed on Nat.beq in recursive definition,
-- i.e., `Nat.beq x y ===> x == y`
-- NOTE: `true = (x == y) ===> x = y`
#testOptimize [ "NormRecFun_16", proof ]
  ∀ (c : Bool) (x y : Nat), if c then Nat.beq x y else eqNat y x ===>
  ∀ (x y : Nat), x = y

-- (∀ (α : Type) (xs ys : List α), [BEq α] → (List.beq xs ys)) →
-- (∀ (β : Type) (xs ys : List β), [BEq β] → (listPolyBeq xs ys))
-- NOTE: Ensures that equivalence can be detected between polymorphic instances
#testOptimize [ "NormRecFun_17", proof ]
  (∀ (α : Type) (xs ys : List α), [BEq α] → (List.beq xs ys)) →
  (∀ (β : Type) (xs ys : List β), [BEq β] → (listPolyBeq xs ys)) ===> True


def isWellFormed
  [LE α] [LE β] [DecidableRel (@LE.le α _)] [DecidableRel (@LE.le β _)]
  (xs : List α) (ys : List β) (xThreshold : α) (yThreshold : β) : Bool :=
 match xs, ys with
 | [], [] => true
 | (x :: xs), (y :: ys) =>
    (x ≤ xThreshold) && (y ≤ yThreshold) && (isWellFormed xs ys xThreshold yThreshold)
 | _, _ => false

def isWellFormedBetaNat
  [LE α] [DecidableRel (@LE.le α _)]
  (xs : List α) (ys : List Nat) (xThreshold : α) (yThreshold : Nat) : Bool :=
 match xs, ys with
 | [], [] => true
 | (x :: xs), (y :: ys) =>
    (x ≤ xThreshold) && (y ≤ yThreshold) && (isWellFormedBetaNat xs ys xThreshold yThreshold)
 | _, _ => false


-- (∀ (α : Type) (xs : List α) (ys : List Nat) (xThreshold : α) (natThreshold : Nat),
--  [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys xThreshold natThreshold)) →
-- (∀ (β : Type) (xs : List β) (ys : List Nat) (xThreshold : β) (natThreshold : Nat),
--  [LE β] → [DecidableRel (@LE.le β _)] → (isWellFormedBetaNat xs ys xThreshold natThreshold)) ===> True
-- NOTE: Ensures that equivalence can be detected for partially instantiated polymorphic functions
#testOptimize [ "NormRecFun_18", proof ]
  (∀ (α : Type) (xs : List α) (ys : List Nat) (xThreshold : α) (natThreshold : Nat),
     [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys xThreshold natThreshold)) →
  (∀ (β : Type) (xs : List β) (ys : List Nat) (xThreshold : β) (natThreshold : Nat),
    [LE β] → [DecidableRel (@LE.le β _)] → (isWellFormedBetaNat xs ys xThreshold natThreshold)) ===> True


def isWellFormedAlphaNat
  [LE β] [DecidableRel (@LE.le β _)]
  (xs : List Nat) (ys : List β) (xThreshold : Nat) (yThreshold : β) : Bool :=
 match xs, ys with
 | [], [] => true
 | (x :: xs), (y :: ys) =>
    (x ≤ xThreshold) && (y ≤ yThreshold) && (isWellFormedAlphaNat xs ys xThreshold yThreshold)
 | _, _ => false

-- (∀ (α : Type) (xs ys : List α), [BEq α] → (List.beq xs ys)) →
-- (∀ (β : Type) (xs ys : List β), [BEq β] → (listPolyBeq xs ys))
-- NOTE: Ensures that equivalence can be detected for partially instantiated polymorphic functions
#testOptimize [ "NormRecFun_19", proof ]
  (∀ (α : Type) (xs : List Nat) (ys : List α) (yThreshold : α) (natThreshold : Nat),
    [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys natThreshold yThreshold)) →
  (∀ (β : Type) (xs : List Nat) (ys : List β) (yThreshold : β) (natThreshold : Nat),
    [LE β] → [DecidableRel (@LE.le β _)] → (isWellFormedAlphaNat xs ys natThreshold yThreshold)) ===> True


-- (∀ (x : Int) (n : Nat), powerN x n > x) →
-- (∀ (y : Int) (m : Nat), Int.pow y m > y) ===> True
#testOptimize [ "NormRecFun_20", proof ]
  (∀ (x : Int) (n : Nat), powerN x n > x) → (∀ (y : Int) (m : Nat), Int.pow y m > y) ===> True

-- (∀ (x y : Nat), addNat x y ≥ x) → (∀ (n m : Nat), n + m ≥ n) ===> True
#testOptimize [ "NormRecFun_21", proof ] (∀ (x y : Nat), addNat x y ≥ x) → (∀ (n m : Nat), n + m ≥ n) ===> True


def subNat (a : Nat) (b : Nat) : Nat :=
  if b = 0 then a
  else Nat.pred (subNat a (Nat.pred b))

-- (∀ (x y : Nat), subNat x y ≤ x) → (∀ (n m : Nat), n - m ≤ n) ===> True
#testOptimize [ "NormRecFun_22", proof ] (∀ (x y : Nat), subNat x y ≤ x) → (∀ (n m : Nat), n - m ≤ n) ===> True

-- (∀ (x y : Nat), y > 0 → mulAlias x y ≥ x) → (∀ (n m : Nat), m > 0 → n * m ≥ n) ===> True
#testOptimize [ "NormRecFun_23", proof ]
  (∀ (x y : Nat), y > 0 → mulAlias x y ≥ x) → (∀ (n m : Nat), m > 0 → n * m ≥ n) ===> True


def divNat (x : Nat) (y : Nat) : Nat :=
  if x ≥ y ∧ y > 0 then
    addNat (divNat (x - y) y) 1
  else 0

-- (∀ (x y : Nat), y > 0 → divNat x y ≤ x) → (∀ (n m : Nat), m > 0 → n / m ≤ n) ===>
-- (∀ (x y : Nat), 0 < y → ¬ x < divNat x y) → (∀ (n m : Nat), 0 < m → ¬ n < Nat.div n m)
-- NOTE: No more detected as equivalent as Nat.div definition has been modified and is
-- not directly considered as a recursive function.
#testOptimize [ "NormRecFun_24", proof ] (norm-result: 1)
  (∀ (x y : Nat), y > 0 → divNat x y ≤ x) → (∀ (n m : Nat), m > 0 → n / m ≤ n) ===>
  (∀ (x y : Nat), 0 < y → ¬ x < divNat x y) → (∀ (n m : Nat), 0 < m → ¬ n < Nat.div n m)

-- (∀ (x y : Nat), x = y → eqNat x y) → (∀ (n m : Nat), n = m → n == m) ===> True
#testOptimize [ "NormRecFun_25", proof ]
  (∀ (x y : Nat), x = y → eqNat x y) → (∀ (n m : Nat), n = m → n == m) ===> True


def bleNat (x : Nat) (y : Nat) : Bool :=
  if x = 0 ∧ y = 0 then true
  else if x = 0 ∧ y ≥ 1 then true
  else if x ≥ 1 ∧ y = 0 then false
  else bleNat (Nat.pred x) (Nat.pred y)

-- (∀ (x y : Nat), x = y → bleNat x y) → (∀ (n m : Nat), n = m → n ≤ m) ===> True
#testOptimize [ "NormRecFun_26", proof ]
  (∀ (x y : Nat), x = y → bleNat x y) → (∀ (n m : Nat), n = m → n ≤ m) ===> True

-- (∀ (x y : Nat), powerNat x y ≥ x) → (∀ (n m : Nat), n ^ m ≥ n) ===> True
#testOptimize [ "NormRecFun_27", proof ]
  (∀ (x y : Nat), powerNat x y ≥ x) → (∀ (n m : Nat), n ^ m ≥ n) ===> True


-- ∀ (w : Nat) (x y : List Nat),
--   (if x == y then List.length x else List.length y) < w →
--   (if listPolyBeq y x then List.length y else List.length x) < w ===>
-- ∀ (w : Nat) (x y : List Nat),
--  Blaster.dite' (x = y) (fun _h : x = y => List.length x) (fun _h : ¬ (x = y) => List.length y) < w →
--  Blaster.dite' (x = y) (fun _h : x = y => List.length y) (fun _h : ¬ (x = y) => List.length x) < w
#testOptimize [ "NormRecFun_26", proof ]
  ∀ (w : Nat) (x y : List Nat),
    (if x == y then List.length x else List.length y) < w →
    (if listPolyBeq y x then List.length y else List.length x) < w ===>
  ∀ (w : Nat) (x y : List Nat),
    Blaster.dite' (x = y) (fun _h : x = y => List.length x) (fun _h : ¬ (x = y) => List.length y) < w →
    Blaster.dite' (x = y) (fun _h : x = y => List.length y) (fun _h : ¬ (x = y) => List.length x) < w

-- ∀ (w : Nat) (c : Bool) (x y : List Nat),
--   (if c = listPolyBeq y x then List.length x else List.length y) < w →
--   (if c = (x == y) then List.length y else List.length x) < w ===>
-- ∀ (w : Nat) (c : Bool) (x y : List Nat),
--   Blaster.dite'
--     (c = listPolyBeq y x)
--     (fun _h : c = listPolyBeq y x => List.length x)
--     (fun _h : ¬ c = listPolyBeq y x => List.length y) < w →
--   Blaster.dite'
--     (c = listPolyBeq x y)
--     (fun _h : c = listPolyBeq x y => List.length y)
--     (fun _h : ¬ c = listPolyBeq x y => List.length x) < w
-- NOTE: It currenlty not possible to replace listPolyBeq with BEq.beq
-- especially when listPolyBEq is encountered first during optimization
#testOptimize [ "NormRecRun_27", proof ]
  ∀ (w : Nat) (c : Bool) (x y : List Nat),
    (if c = listPolyBeq y x then List.length x else List.length y) < w →
    (if c = (x == y) then List.length y else List.length x) < w ===>
  ∀ (w : Nat) (c : Bool) (x y : List Nat),
    Blaster.dite'
      (c = listPolyBeq y x)
      (fun _h : c = listPolyBeq y x => List.length x)
      (fun _h : ¬ c = listPolyBeq y x => List.length y) < w →
    Blaster.dite'
      (c = listPolyBeq x y)
      (fun _h : c = listPolyBeq x y => List.length y)
      (fun _h : ¬ c = listPolyBeq x y => List.length x) < w


inductive Either (α : Type u) (β : Type v) where
 | Left : α -> Either α β
 | Right : β -> Either α β

def listLengthOne : List (Either α β) → Nat
  | [] => 0
  | _ :: as => 1 + listLengthOne as

def listLengthTwo : List (Either Nat Int) → Nat
  | [] => 0
  | _ :: as => 1 + listLengthTwo as

-- ∀ (xs : List (Either Nat Int)), listLengthTwo xs = listLengthOne xs ===> True
#testOptimize [ "NormRecFun_28", proof ]
∀ (xs : List (Either Nat Int)), listLengthTwo xs = listLengthOne xs ===> True

-- ∀ (xs : List (Either Nat Int)), listLengthTwo xs = List.length xs ===> True
#testOptimize [ "NormRecFun_29", proof ]
∀ (xs : List (Either Nat Int)), listLengthTwo xs = List.length xs ===> True

-- ∀ (xs : List (Either Nat Int)), listLengthOne xs = List.length xs ===> True
#testOptimize [ "NormRecFun_30", proof ]
∀ (xs : List (Either Nat Int)), listLengthOne xs = List.length xs ===> True


def leNat (a : Nat) (b : Nat) : Bool :=
  match a, b with
  | Nat.zero, Nat.zero   => true
  | Nat.zero, Nat.succ _ => true
  | Nat.succ _, Nat.zero   => false
  | Nat.succ n, Nat.succ m => leNat n m

-- ∀ (x y : Nat), Nat.ble x y = leNat x y ===> True
-- NOTE: Equivalence detection with opaque function
-- NOTE: Also verify effect of normalization performed on Nat.ble in recursive definition,
-- i.e., `Nat.ble x y ===> decide (x ≤ y)`
#testOptimize [ "NormRecFun_31", proof ] ∀ (x y : Nat), Nat.ble x y = leNat x y ===> True


-- ∀ (c : Bool) (x y : Nat), if c then Nat.ble x y else leNat y x ===>
-- ∀ (x y : Nat), ¬ y < x
-- NOTE: Equivalence detection with opaque function
-- NOTE: Also verify effect of normalization performed on Nat.beq in recursive definition,
-- i.e., `Nat.ble x y ===> decide (x ≤ y)`
-- NOTE: `true = decide (x ≤ y) ===> x ≤ y`
#testOptimize [ "NormRecFun_32", proof ]
  ∀ (c : Bool) (x y : Nat), if c then Nat.ble x y else leNat x y ===>
  ∀ (x y : Nat), ¬ y < x

-- ∀ (x y : Nat), addNat (x * y) (y + 1) = x * y + (y + 1) ===> True
-- NOTE: Equivalence detection on an application whose arguments are not variables
#testOptimize [ "NormRecFun_33", proof ] ∀ (x y : Nat), addNat (x * y) (y + 1) = x * y + (y + 1) ===> True

-- ∀ (α : Type u) (β : Type v) (xs ys : List α) (zs ws : List β), [BEq α] → [BEq β] →
--   listPolyBeq xs ys = (xs == ys) ∧ listPolyBeq zs ws = (zs == ws) ===> True
-- NOTE: Equivalence detection on the same function at two universes
universe u v in
#testOptimize [ "NormRecFun_34", proof ]
  ∀ (α : Type u) (β : Type v) (xs ys : List α) (zs ws : List β), [BEq α] → [BEq β] →
    listPolyBeq xs ys = (xs == ys) ∧ listPolyBeq zs ws = (zs == ws) ===> True

/-! Test cases to validate when match expressions and recursive functions are NOT wrongly
    declared as equivalent.
-/

def powerNAddOne (a : Int) (n : Nat) : Int :=
  match n with
  | Nat.zero => 1
  | Nat.succ n' => (a + 1) * powerNAddOne a n'

-- ∀ (x : Int) (n : Nat), powerNAddOne x n = x ^ n ===>
-- ∀ (x : Int) (n : Nat), Int.pow x n = powerNAddOne x n
#testOptimize [ "NormRecUnchanged_1", proof ]
  ∀ (x : Int) (n : Nat), powerNAddOne x n = x ^ n ===>
  ∀ (x : Int) (n : Nat), Int.pow x n = powerNAddOne x n

def addNatBug (a : Nat) (b : Nat) : Nat :=
 match a, b with
 | _, Nat.zero => 0
 | _, Nat.succ b => Nat.succ (addNatBug a b)

-- ∀ (x y : Nat), addNatBug x y = x + y ===>
-- ∀ (x y : Nat), Nat.add x y = addNatBug x y
#testOptimize [ "NormRecUnchanged_2", proof ]
  ∀ (x y : Nat), addNatBug x y = x + y ===> ∀ (x y : Nat), Nat.add x y = addNatBug x y


def listNatBeqInverse (xs : List Nat) (ys : List Nat) : Bool :=
 match xs, ys with
 | x :: xs, y :: ys => listNatBeqInverse xs ys && y == x
 | [], [] => true
 | _, _ => false

-- ∀ (xs ys : List Nat), xs == ys = listNatRevertBeq xs ys ===>
-- ∀ (xs ys : List Nat), (true = listNatBeqInverse xs ys) = (xs = ys)
-- NOTE: Test cases to ensure that structural equivalence no match are not wrongly applied
#testOptimize [ "NormRecUnchanged_3", proof ]
  ∀ (xs ys : List Nat), (xs == ys) = listNatBeqInverse xs ys ===>
  ∀ (xs ys : List Nat), (true = listNatBeqInverse xs ys) = (xs = ys)


def listPolyBeqInverse [BEq α] (xs : List α) (ys : List α) : Bool :=
 match xs, ys with
 | x :: xs, y :: ys => listPolyBeqInverse xs ys && x == y
 | [], [] => true
 | _, _ => false


-- ∀ (α : Type) (xs ys : List α), [BEq α] → listPolyBeq xs ys = (xs == ys) ===>
-- ∀ (α : Type) (xs ys : List α), [BEq α] → List.beq xs ys = listPolyBeqInverse xs ys
-- NOTE: Test cases to ensure that structural equivalence no match are not wrongly applied
#testOptimize [ "NormRecUnchanged_4", proof ]
  ∀ (α : Type) (xs ys : List α), [BEq α] → listPolyBeqInverse xs ys = (xs == ys) ===>
  ∀ (α : Type) (xs ys : List α), [BEq α] → List.beq xs ys = listPolyBeqInverse xs ys


-- ∀ (xs ys : List Nat), listPolyBeq xs ys = listPolyBeqInverse xs ys ===>
-- ∀ (xs ys : List Nat), listPolyBeq xs ys = listPolyBeqInverse xs ys
-- NOTE: Test cases to ensure that structural equivalence no match are not wrongly applied
#testOptimize [ "NormRecUnchanged_5", proof ]
  ∀ (xs ys : List Nat), listPolyBeq xs ys = listPolyBeqInverse xs ys ===>
  ∀ (xs ys : List Nat), listPolyBeq xs ys = listPolyBeqInverse xs ys


def mulNatBug (x : Nat) (y : Nat) : Nat :=
 match x, y with
 | _, Nat.zero => 0
 | _, Nat.succ b => addNatBug x (mulNatBug x b)


def powerNatBug (a : Nat) (n : Nat) : Nat :=
  match n with
  | Nat.zero => 1
  | Nat.succ n' => mulNatBug a (powerNatBug a n')


-- ∀ (x y : Nat), powerNatBug x y = x ^ y ===>
-- ∀ (x y : Nat), Nat.pow x y = powerNatBug x y
#testOptimize [ "NormRecUnchanged_6", proof ]
  ∀ (x y : Nat), powerNatBug x y = x ^ y ===> ∀ (x y : Nat), Nat.pow x y = powerNatBug x y


def polyMul [Mul α] (x : α) (y : α) : α := x * y

-- ∀ (x y z : Int), polyMul x y > z → polyMul x.toNat y.toNat > z.toNat ===>
-- ∀ (x y z : Int), z < Int.mul x y → z.toNat < Nat.mul x.toNat y.toNat
#testOptimize [ "NormRecUnchanged_7", proof ]
  ∀ (x y z : Int), polyMul x y > z → polyMul x.toNat y.toNat > z.toNat ===>
  ∀ (x y z : Int), z < Int.mul x y → z.toNat < Nat.mul x.toNat y.toNat


-- ∀ (a b : List Int) (c d : List Nat), (listPolyBeq a b) = (listPolyBeq c d) ===>
-- ∀ (a b : List Int) (c d : List Nat), (listPolyBeq a b) = (listPolyBeq c d)
-- NOTE: test case to ensure that structural equivalence is not performed
-- on polymorphic function instantiated with different types.
#testOptimize [ "NormRecUnchanged_8", proof ]
  ∀ (a b : List Int) (c d : List Nat), (listPolyBeq a b) = (listPolyBeq c d) ===>
  ∀ (a b : List Int) (c d : List Nat), (listPolyBeq a b) = (listPolyBeq c d)


-- (∀ (xs ys : List Int), (List.beq xs ys)) → (∀ (β : Type) (xs ys : List β), [BEq β] → (listPolyBeq xs ys)) ===>
-- (∀ (xs ys : List Int), true = (List.beq xs ys)) → (∀ (β : Type) (xs ys : List β), [BEq β] → true = (listPolyBeq xs ys))
#testOptimize [ "NormRecUnchanged_9", proof ]
  (∀ (xs ys : List Int), (List.beq xs ys)) →
    (∀ (β : Type) (xs ys : List β), [BEq β] → (listPolyBeq xs ys)) ===>
  (∀ (xs ys : List Int), true = (List.beq xs ys)) →
    (∀ (β : Type) (xs ys : List β), [BEq β] → true = (listPolyBeq xs ys))


-- (∀ (α : Type) (xs : List α) (ys : List Int) (xThreshold : α) (yThreshold : Int),
--   [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys xThreshold yThreshold)) →
-- (∀ (β : Type) (xs : List β) (ys : List Nat) (xThreshold : β) (yThreshold : Nat),
--   [LE β] → [DecidableRel (@LE.le β _)] → (isWellFormedBetaNat xs ys xThreshold yThreshold)) ===>
-- (∀ (α : Type) (xs : List α) (ys : List Int) (xThreshold : α) (yThreshold : Int),
--  [LE α] → [DecidableRel (@LE.le α _)] → true = (isWellFormed xs ys xThreshold yThreshold)) →
-- (∀ (β : Type) (xs : List β) (ys : List Nat) (xThreshold : β) (yThreshold : Nat),
--  [LE β] → [DecidableRel (@LE.le β _)] → true = (isWellFormedBetaNat xs ys xThreshold yThreshold))
-- NOTE: test case to ensure that structural equivalence is not performed on
-- partially instantiated polymorphic function with different types
#testOptimize [ "NormRecUnchanged_10", proof ]
  (∀ (α : Type) (xs : List α) (ys : List Int) (xThreshold : α) (yThreshold : Int),
    [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys xThreshold yThreshold)) →
  (∀ (β : Type) (xs : List β) (ys : List Nat) (xThreshold : β) (yThreshold : Nat),
    [LE β] → [DecidableRel (@LE.le β _)] →
    (isWellFormedBetaNat xs ys xThreshold yThreshold)) ===>
  (∀ (α : Type) (xs : List α) (ys : List Int) (xThreshold : α) (yThreshold : Int),
    [LE α] → [DecidableRel (@LE.le α _)] → true = (isWellFormed xs ys xThreshold yThreshold)) →
  (∀ (β : Type) (xs : List β) (ys : List Nat) (xThreshold : β) (yThreshold : Nat),
    [LE β] → [DecidableRel (@LE.le β _)] → true = (isWellFormedBetaNat xs ys xThreshold yThreshold))

-- (∀ (α : Type) (xs : List α) (ys : List Nat) (xThreshold : α) (yThreshold : Nat),
--  [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys xThreshold yThreshold)) →
-- (∀ (β : Type) (xs : List Nat) (ys : List β) (xThreshold : Nat) (yThreshold : β),
--  [LE β] → [DecidableRel (@LE.le β _)] →
--  (isWellFormedAlphaNat xs ys xThreshold yThreshold)) ===>
-- (∀ (α : Type) (xs : List α) (ys : List Nat) (xThreshold : α) (yThreshold : Nat),
--  [LE α] → [DecidableRel (@LE.le α _)] → true = (isWellFormed xs ys xThreshold yThreshold)) →
-- (∀ (β : Type) (xs : List Nat) (ys : List β) (xThreshold : Nat) (yThreshold : β),
--  [LE β] → [DecidableRel (@LE.le β _)] →
--  true = (isWellFormedAlphaNat xs ys xThreshold yThreshold))
-- NOTE: test case to ensure that structural equivalence is not performed on
-- partially instantiated polymorphic function with different types
#testOptimize [ "NormRecUnchanged_11", proof ]
  (∀ (α : Type) (xs : List α) (ys : List Nat) (xThreshold : α) (yThreshold : Nat),
    [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys xThreshold yThreshold)) →
  (∀ (β : Type) (xs : List Nat) (ys : List β) (xThreshold : Nat) (yThreshold : β),
    [LE β] → [DecidableRel (@LE.le β _)] → (isWellFormedAlphaNat xs ys xThreshold yThreshold)) ===>
  (∀ (α : Type) (xs : List α) (ys : List Nat) (xThreshold : α) (yThreshold : Nat),
    [LE α] → [DecidableRel (@LE.le α _)] → true = (isWellFormed xs ys xThreshold yThreshold)) →
  (∀ (β : Type) (xs : List Nat) (ys : List β) (xThreshold : Nat) (yThreshold : β),
    [LE β] → [DecidableRel (@LE.le β _)] → true = (isWellFormedAlphaNat xs ys xThreshold yThreshold))


-- (∀ (α : Type) (xs ys : List α), [BEq α] → (List.beq xs ys)) →
-- (∀ (β : Type) (xs ys : List β), [BEq β] → (listPolyBeq xs ys))
-- NOTE: test case to ensure that structural equivalence is not performed on
-- partially instantiated polymorphic function with different types
#testOptimize [ "NormRecUnchanged_12", proof ]
  (∀ (α : Type) (xs : List Int) (ys : List α) (xThreshold : Int) (yThreshold : α),
    [LE α] → [DecidableRel (@LE.le α _)] → (isWellFormed xs ys xThreshold yThreshold)) →
  (∀ (β : Type) (xs : List Nat) (ys : List β) (xThreshold : Nat) (yThreshold : β),
    [LE β] → [DecidableRel (@LE.le β _)] → (isWellFormedAlphaNat xs ys xThreshold yThreshold)) ===>
  (∀ (α : Type) (xs : List Int) (ys : List α) (xThreshold : Int) (yThreshold : α),
    [LE α] → [DecidableRel (@LE.le α _)] → true = (isWellFormed xs ys xThreshold yThreshold)) →
  (∀ (β : Type) (xs : List Nat) (ys : List β) (xThreshold : Nat) (yThreshold : β),
    [LE β] → [DecidableRel (@LE.le β _)] → true = (isWellFormedAlphaNat xs ys xThreshold yThreshold))

class Size (α : Type u) where
  size : α → Nat

def mapOption [Size α] (x : Option α) : Nat :=
 match x with
 | none => 0
 | some a => Size.size a

def listMapOption [Size α] (xs : List (Option α)) : List Nat :=
  match xs with
  | [] => []
  | a :: as => mapOption a :: listMapOption as

-- ∀ (α : Type) (xs : List (Option α)), [Size α] →
--  List.map mapOption xs = listMapOption xs ===>
-- ∀ (α : Type) (xs : List (Option α)), [Size α] →
--   listMapOption xs =
--   List.map
--    (λ (x : Option α) =>
--      mapOption.match_1
--      (λ (_ : Option α) => Nat)
--      x
--      (λ (_ : Unit) => 0)
--      (λ (a : α) => Size.size a)
--   ) xs
-- NOTE: Test case illustrating that some structural equivalence are still left detected
-- NOTE: This test case can result to `True` when specializing rec function with fun or constant arguments.
#testOptimize [ "NormRecUnchanged_13", proof ] (norm-result: 1)
  ∀ (α : Type) (xs : List (Option α)), [Size α] → List.map mapOption xs = listMapOption xs ===>
  ∀ (α : Type) (xs : List (Option α)), [Size α] →
    listMapOption xs =
    List.map
    (λ (x : Option α) =>
       mapOption.match_1
       (λ (_ : Option α) => Nat)
       x
       (λ (_ : Unit) => 0)
       (λ (a : α) => Size.size a)
    ) xs


-- (∀ (α : Type) (xs : List (Option α)), [Size α] →
--    List.foldr Nat.add 1 (List.map mapOption xs) > 1 ) →
--   (∀ (β : Type) (xs : List (Option β)), [Size β] →
--     List.foldr Nat.add 1 (listMapOption xs) > 0 ) ===>
-- (∀ (α : Type) (xs : List (Option α)), [Size α] →
--    0 < List.foldr Nat.add 1 (List.map
--     (λ (x : Option α) =>
--        mapOption.match_1
--        (λ (_ : Option α) => Nat)
--        x
--        (λ (_ : Unit) => 0)
--        (λ (a : α) => Size.size a)
--     ) xs) ) →
--   (∀ (β : Type) (xs : List (Option β)), [Size β] →
--     0 < List.foldr Nat.add 1 (listMapOption xs) )
-- NOTE: Test case illustrating that some structural equivalence are still left detected
-- NOTE: This test case can result to `True` when specializing rec function
-- with fun or constant arguments. We should also check how to resolve
-- the polymorphic instance on `listMapOption`.
#testOptimize [ "NormRecUnchanged_14", proof ] (norm-result: 1)
  (∀ (α : Type) (xs : List (Option α)), [Size α] → List.foldr Nat.add 1 (List.map mapOption xs) > 0 ) →
    (∀ (β : Type) (xs : List (Option β)), [Size β] → List.foldr Nat.add 1 (listMapOption xs) > 0 ) ===>
  (∀ (α : Type) (xs : List (Option α)), [Size α] →
    0 < List.foldr Nat.add 1 (List.map
    (λ (x : Option α) =>
       mapOption.match_1
       (λ (_ : Option α) => Nat)
       x
       (λ (_ : Unit) => 0)
       (λ (a : α) => Size.size a)
    ) xs) ) →
  (∀ (β : Type) (xs : List (Option β)), [Size β] → 0 < List.foldr Nat.add 1 (listMapOption xs) )

def modNat (x : Nat) (y : Nat) : Nat :=
 if x = 0 then 0
 else modAux x y
where
  modAux (a : Nat) (b : Nat) : Nat :=
    if a ≥ b ∧ b > 0 then modAux (a - b) b
    else b

-- (∀ (x y : Nat), y > 0 → modNat x y < y) → (∀ (n m : Nat), m > 0 → n % m < n) ===>
-- (∀ (x y : Nat), 0 < y → Blaster.dite' (0 = x) (fun _h : 0 = x => 0) (fun _h : ¬ 0 = x => modNat.modAux x y) < y) →
--   (∀ (n m : Nat), 0 < m → Nat.mod n m < n)
-- NOTE: Test case can result to `True` when implementing structural
-- equivalence with opaque function.
#testOptimize [ "NormRecUnchanged_15", proof ] (norm-result: 1)
  (∀ (x y : Nat), y > 0 → modNat x y < y) → (∀ (n m : Nat), m > 0 → n % m < n) ===>
  (∀ (x y : Nat), 0 < y → Blaster.dite' (0 = x) (fun _h : 0 = x => 0) (fun _h : ¬ 0 = x => modNat.modAux x y) < y) →
    (∀ (n m : Nat), 0 < m → Nat.mod n m < n)


mutual
inductive A
  | self : A → A
  | other : B → A
  | empty
inductive B
  | self : B → B
  | other : A → B
  | empty
end

mutual
def sizeAOne : A → Nat
  | .self a => sizeAOne a + 1
  | .other b => sizeBOne b + 1
  | .empty => 0

def sizeBOne : B → Nat
  | .self b => sizeBOne b + 1
  | .other a => sizeAOne a + 1
  | .empty => 0
end


mutual
def sizeATwo : A → Nat
  | .self a => addNat 1 (sizeATwo a)
  | .other b => addNat 1 (sizeBTwo b)
  | .empty => 0

def sizeBTwo : B → Nat
  | .self b => addNat 1 (sizeBTwo b)
  | .other a => addNat 1 (sizeATwo a)
  | .empty => 0
end

-- ∀ (a : A), sizeAOne a = sizeATwo a ===> ∀ (a : A), sizeAOne a = sizeATwo a
-- NOTE: Test case can result to `True` when implementing structural equivalence
-- on mutually recursive functions
#testOptimize [ "NormRecUnchanged_16", proof ]
  ∀ (a : A), sizeAOne a = sizeATwo a ===> ∀ (a : A), sizeAOne a = sizeATwo a

-- (∀ (a : A), sizeAOne (A.self a) > sizeAOne a) → (∀ (a : A), sizeATwo (A.self a) > sizeATwo a) ===>
-- (∀ (a : A), sizeAOne a < Nat.add 1 (sizeAOne a)) → (∀ (a : A), sizeATwo a < Nat.add 1 (sizeATwo a))
-- NOTE: Test case reduce to True due to advanced rewriting rule on LT.
#testOptimize [ "NormRecUnchanged_17" ] (norm-result: 1)
  (∀ (a : A), sizeAOne (A.self a) > sizeAOne a) → (∀ (a : A), sizeATwo (A.self a) > sizeATwo a) ===> True

-- ∀ (b : B), sizeBOne b = sizeBTwo b ===> ∀ (b : B), sizeBOne b = sizeBTwo b
-- NOTE: Test case can result to `True` when implementing structural equivalence
-- on mutually recursive functions
#testOptimize [ "NormRecUnchanged_18", proof ]
  ∀ (b : B), sizeBOne b = sizeBTwo b ===> ∀ (b : B), sizeBOne b = sizeBTwo b

-- (∀ (b : B), sizeBOne (B.self b) > sizeBOne b) → (∀ (b : B), sizeBTwo (B.self b) > sizeBTwo b) ===>
-- (∀ (b : B), sizeBOne b < Nat.add 1 (sizeBOne b)) → (∀ (b : B), sizeBTwo b < Nat.add 1 (sizeBTwo b))
-- NOTE: Test case can result to `True` when implementing structural equivalence
-- on mutually recursive functions
-- NOTE: Test case reduce to True due to advanced rewriting rule on LT.
#testOptimize [ "NormRecUnchanged_19" ] (norm-result: 1)
  (∀ (b : B), sizeBOne (B.self b) > sizeBOne b) → (∀ (b : B), sizeBTwo (B.self b) > sizeBTwo b) ===> True

-- ∀ (α : Type) (β : Type) (xs : List (Either α β)), listLengthOne xs = List.length xs ===>
-- ∀ (α : Type) (β : Type) (xs : List (Either α β)), List.length xs = listLengthOne xs
-- NOTE: We can't unify lhs type
#testOptimize [ "NormRecUnchanged_20", proof ]
∀ (α : Type) (β : Type) (xs : List (Either α β)), listLengthOne xs = List.length xs ===>
∀ (α : Type) (β : Type) (xs : List (Either α β)), List.length xs = listLengthOne xs

end Tests.RecFun
