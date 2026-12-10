import Lean
import Blaster
import Tests.Utils

open Lean Elab Command Term

namespace Tests.DerivedFacts
/-! ## Test objectives to validate the facts derived from hypotheses (see `addHypotheses`)

When a hypothesis `h : e` is added to the hypothesis map, additional facts entailed by `e` are
added as well (forward derivation). A fact is observable when a conclusion stating it is reduced
to `True`. Each section also contains cases where a fact that is *not* entailed is left untouched
(a conclusion `c` that is not entailed is kept, or the statement is reduced to `… → ¬c` when the
conclusion is contradicted by the hypothesis).
-/

/-! ### Conjunction `a ∧ b`: both `a` and `b` are added (recursively). -/

-- (a ∧ b) → c → a ===> True
#testOptimize [ "DerivedAnd_1" ] ∀ (a b c : Prop), (a ∧ b) → c → a ===> True

-- (a ∧ b) → c → b ===> True
#testOptimize [ "DerivedAnd_2" ] ∀ (a b c : Prop), (a ∧ b) → c → b ===> True

-- (a ∧ (b ∧ c)) → c ===> True
#testOptimize [ "DerivedAnd_3" ] ∀ (a b c : Prop), (a ∧ (b ∧ c)) → c ===> True

-- ((a ∧ b) ∧ c) → b ===> True
#testOptimize [ "DerivedAnd_4" ] ∀ (a b c : Prop), ((a ∧ b) ∧ c) → b ===> True

-- (a ∧ b) → c ===> (a ∧ b) → c
#testOptimize [ "DerivedAnd_5" ] ∀ (a b c : Prop), (a ∧ b) → c ===> ∀ (a b c : Prop), (a ∧ b) → c


/-! ### Negated disjunction `¬ (a ∨ b)`: both `¬ a` and `¬ b` are added (recursively). -/

-- ¬ (a ∨ b) → c → ¬ a ===> True
#testOptimize [ "DerivedNotOr_1" ] ∀ (a b c : Prop), ¬ (a ∨ b) → c → ¬ a ===> True

-- ¬ (a ∨ b) → ¬ b ===> True
#testOptimize [ "DerivedNotOr_2" ] ∀ (a b : Prop), ¬ (a ∨ b) → ¬ b ===> True

-- ¬ (a ∨ (b ∨ c)) → ¬ c ===> True
#testOptimize [ "DerivedNotOr_3" ] ∀ (a b c : Prop), ¬ (a ∨ (b ∨ c)) → ¬ c ===> True

-- ¬ ((a ∧ b) ∨ c) → ¬ (a ∧ b) ===> True
#testOptimize [ "DerivedNotOr_4" ] ∀ (a b c : Prop), ¬ ((a ∧ b) ∨ c) → ¬ (a ∧ b) ===> True

-- (¬ (a ∨ b) ∧ c) → ¬ a ===> True
#testOptimize [ "DerivedNotOr_5" ] ∀ (a b c : Prop), (¬ (a ∨ b) ∧ c) → ¬ a ===> True

-- ¬ (a ∨ b) → a ===> a ∨ b
-- NOTE: `¬ a` is in the hypothesis map, hence `a` is reduced to `False` and `¬ (a ∨ b) → False` to `a ∨ b`
#testOptimize [ "DerivedNotOr_6" ] ∀ (a b : Prop), ¬ (a ∨ b) → a ===> ∀ (a b : Prop), a ∨ b

-- ¬ (a ∨ b) → c ===> ¬ (a ∨ b) → c
#testOptimize [ "DerivedNotOr_7" ] ∀ (a b c : Prop), ¬ (a ∨ b) → c ===> ∀ (a b c : Prop), ¬ (a ∨ b) → c


/-! ### Negation facts (`addNotPropFacts`):
     - `¬ (false = e)` adds `true = e`;  `¬ (true = e)` adds `false = e` (with Type(e) = Bool)
     - `true = e` adds `¬ (false = e)`;  `false = e` adds `¬ (true = e)` (with Type(e) = Bool)
     - `¬ (¬ a)` adds `a`
     - `¬ (0 < n)` adds `0 = n`;  `¬ (0 = n)` adds `0 < n` (with Type(n) = Nat)
     - `¬ (n < N)` with `N ≠ 0` adds `0 < n` and `¬ (0 = n)` (with Type(n) = Nat)
     - `¬ (a < N)` with `N > 0` adds `0 < a`, `¬ (0 = a)` and `¬ (a < 0)` (with Type(a) = Int)
     - `¬ (N < a)` with `N < 0` adds `a < 0`, `¬ (0 = a)` and `¬ (0 < a)` (with Type(a) = Int)
     - `¬ (n < N)` with `N ≠ 0` adds `"N - 1" < n` and `¬ ("N - 1" = n)` (with Type(n) = Nat)
     - `¬ (N < n)` with `N ≠ 0` adds `n < "N + 1"` and `¬ ("N + 1" = n)` (with Type(n) = Nat)
     - `¬ (a < N)` adds `"N - 1" < a` and `¬ ("N - 1" = a)` (with Type(a) = Int)
     - `¬ (N < a)` adds `a < "N + 1"` and `¬ ("N + 1" = a)` (with Type(a) = Int)
     Note that a hypothesis `¬ (n < N)` is normalized to `"N - 1" < n` (and `¬ (N < n)` to `n < "N + 1"`)
     before being added to the hypothesis map, so the facts of the last two cases are only derived from a
     negated disjunction `¬ (c ∨ n < N)`; for the normalized forms see `addRelNatFacts` and `addRelIntFacts`.
     Note that `a ≤ b` is normalized to `¬ (b < a)` and `a ≥ b` to `¬ (a < b)`, so the last three
     cases cover the sign information given by non-strict bounds (`5 ≤ a`, `a ≤ -5`, `a ≥ 5`).
     Note also that a conclusion `¬ (false = x)` is normalized to `true = x` (and `¬ (true = x)` to
     `false = x`) before being looked up, and that a `dite'`/`ite` on `false = x` is swapped to one on
     `true = x`: the facts `¬ (false = x)` / `¬ (true = x)` derived from `true = x` / `false = x` are
     therefore only observable through an occurrence of `false = x` / `true = x` in a disjunction, a
     conjunction or the premise of an implication (`DerivedNot_51` to `DerivedNot_60`).
-/

-- ¬ (false = a) → c → true = a ===> True
#testOptimize [ "DerivedNot_1" ] ∀ (a : Bool) (c : Prop), ¬ (false = a) → c → true = a ===> True

-- ¬ (true = a) → c → false = a ===> True
#testOptimize [ "DerivedNot_2" ] ∀ (a : Bool) (c : Prop), ¬ (true = a) → c → false = a ===> True

-- ¬ (a = false) → c → a = true ===> True
#testOptimize [ "DerivedNot_3" ] ∀ (a : Bool) (c : Prop), ¬ (a = false) → c → a = true ===> True

-- true = a → c → ¬ (false = a) ===> True
#testOptimize [ "DerivedNot_4" ] ∀ (a : Bool) (c : Prop), true = a → c → ¬ (false = a) ===> True

-- false = a → c → ¬ (true = a) ===> True
#testOptimize [ "DerivedNot_5" ] ∀ (a : Bool) (c : Prop), false = a → c → ¬ (true = a) ===> True

-- a → c → ¬ (a = false) ===> True (with Type(a) = Bool)
#testOptimize [ "DerivedNot_6" ] ∀ (a : Bool) (c : Prop), a → c → ¬ (a = false) ===> True

-- (!a) → c → ¬ (a = true) ===> True (with Type(a) = Bool)
#testOptimize [ "DerivedNot_7" ] ∀ (a : Bool) (c : Prop), (!a) → c → ¬ (a = true) ===> True

-- ¬ (¬ a) → b → a ===> True
#testOptimize [ "DerivedNot_8" ] ∀ (a b : Prop), ¬ (¬ a) → b → a ===> True

-- ¬ (¬ (a ∧ b)) → a ===> True
#testOptimize [ "DerivedNot_9" ] ∀ (a b : Prop), ¬ (¬ (a ∧ b)) → a ===> True

-- ¬ (0 < n) → c → 0 = n ===> True
#testOptimize [ "DerivedNot_10" ] ∀ (n : Nat) (c : Prop), ¬ (0 < n) → c → 0 = n ===> True

-- ¬ (0 < n) → n + m = m ===> True
#testOptimize [ "DerivedNot_11" ] ∀ (n m : Nat), ¬ (0 < n) → n + m = m ===> True

-- ¬ (0 = n) → c → 0 < n ===> True
#testOptimize [ "DerivedNot_12" ] ∀ (n : Nat) (c : Prop), ¬ (0 = n) → c → 0 < n ===> True

-- n ≠ 0 → c → 0 < n ===> True
#testOptimize [ "DerivedNot_13" ] ∀ (n : Nat) (c : Prop), n ≠ 0 → c → 0 < n ===> True

-- ¬ (0 = n) → c → n = 0 ===> 0 < n → ¬ c
#testOptimize [ "DerivedNot_14" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (0 = n) → c → n = 0 ===> ∀ (n : Nat) (c : Prop), 0 < n → ¬ c

-- ¬ (n < 5) → c → 0 < n ===> True  (Nat, N ≠ 0)
#testOptimize [ "DerivedNot_15" ] ∀ (n : Nat) (c : Prop), ¬ (n < 5) → c → 0 < n ===> True

-- ¬ (n < 5) → c → ¬ (0 = n) ===> True
#testOptimize [ "DerivedNot_16" ] ∀ (n : Nat) (c : Prop), ¬ (n < 5) → c → ¬ (0 = n) ===> True

-- 5 ≤ n → c → 0 < n ===> True  (`5 ≤ n` is normalized to `¬ (n < 5)`)
#testOptimize [ "DerivedNot_17" ] ∀ (n : Nat) (c : Prop), 5 ≤ n → c → 0 < n ===> True

-- n ≥ 5 → c → n ≠ 0 ===> True
#testOptimize [ "DerivedNot_18" ] ∀ (n : Nat) (c : Prop), n ≥ 5 → c → n ≠ 0 ===> True

-- 1 ≤ n → c → 0 < n ===> True
#testOptimize [ "DerivedNot_19" ] ∀ (n : Nat) (c : Prop), 1 ≤ n → c → 0 < n ===> True

-- ¬ (n < 5) → n / n = 1 ===> True
-- NOTE: `n / n = 1` requires `¬ (0 = n)`, derived from `¬ (n < 5)`
#testOptimize [ "DerivedNot_20" ] ∀ (n : Nat), ¬ (n < 5) → n / n = 1 ===> True

-- 5 ≤ n → m < m + n ===> True
#testOptimize [ "DerivedNot_21" ] ∀ (n m : Nat), 5 ≤ n → m < m + n ===> True

-- ¬ (c ∨ n < 5) → 0 < n ===> True
#testOptimize [ "DerivedNot_22" ] ∀ (n : Nat) (c : Prop), ¬ (c ∨ n < 5) → 0 < n ===> True

-- ¬ (n < 5) → c → n = 0 ===> 4 < n → ¬ c
#testOptimize [ "DerivedNot_23" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (n < 5) → c → n = 0 ===> ∀ (n : Nat) (c : Prop), 4 < n → ¬ c

-- ¬ (n < 0) → c → 0 < n ===> c → 0 < n  (no derivation when N = 0: `¬ (n < 0)` is simply `True`)
#testOptimize [ "DerivedNot_24" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (n < 0) → c → 0 < n ===> ∀ (n : Nat) (c : Prop), c → 0 < n

-- ¬ (5 < n) → c → 0 < n ===> n < 6 → c → 0 < n  (no derivation from an upper bound)
#testOptimize [ "DerivedNot_25" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (5 < n) → c → 0 < n ===> ∀ (n : Nat) (c : Prop), n < 6 → c → 0 < n

-- ¬ (c ∨ n < 0) → 0 < n ===> ¬ c → 0 < n  (no derivation when N = 0)
#testOptimize [ "DerivedNot_26" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (c ∨ n < 0) → 0 < n ===> ∀ (n : Nat) (c : Prop), ¬ c → 0 < n

-- ¬ (a < 5) → c → 0 < a ===> True  (Int, N > 0)
#testOptimize [ "DerivedNot_27" ] ∀ (a : Int) (c : Prop), ¬ (a < 5) → c → 0 < a ===> True

-- ¬ (a < 5) → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedNot_28" ] ∀ (a : Int) (c : Prop), ¬ (a < 5) → c → ¬ (0 = a) ===> True

-- ¬ (a < 5) → c → ¬ (a < 0) ===> True
#testOptimize [ "DerivedNot_29" ] ∀ (a : Int) (c : Prop), ¬ (a < 5) → c → ¬ (a < 0) ===> True

-- 5 ≤ a → c → 0 ≤ a ===> True
#testOptimize [ "DerivedNot_30" ] ∀ (a : Int) (c : Prop), 5 ≤ a → c → 0 ≤ a ===> True

-- a ≥ 5 → c → a ≠ 0 ===> True
#testOptimize [ "DerivedNot_31" ] ∀ (a : Int) (c : Prop), a ≥ 5 → c → a ≠ 0 ===> True

-- 1 ≤ a → c → 0 < a ===> True
#testOptimize [ "DerivedNot_32" ] ∀ (a : Int) (c : Prop), 1 ≤ a → c → 0 < a ===> True

-- ¬ (-5 < a) → c → a < 0 ===> True  (Int, N < 0)
#testOptimize [ "DerivedNot_33" ] ∀ (a : Int) (c : Prop), ¬ (-5 < a) → c → a < 0 ===> True

-- ¬ (-5 < a) → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedNot_34" ] ∀ (a : Int) (c : Prop), ¬ (-5 < a) → c → ¬ (0 = a) ===> True

-- ¬ (-5 < a) → c → ¬ (0 < a) ===> True
#testOptimize [ "DerivedNot_35" ] ∀ (a : Int) (c : Prop), ¬ (-5 < a) → c → ¬ (0 < a) ===> True

-- a ≤ -5 → c → a ≤ 0 ===> True
#testOptimize [ "DerivedNot_36" ] ∀ (a : Int) (c : Prop), a ≤ -5 → c → a ≤ 0 ===> True

-- a ≤ -1 → c → a ≠ 0 ===> True
#testOptimize [ "DerivedNot_37" ] ∀ (a : Int) (c : Prop), a ≤ -1 → c → a ≠ 0 ===> True

-- ¬ (a < 5) → a / a = 1 ===> True
#testOptimize [ "DerivedNot_38" ] ∀ (a : Int), ¬ (a < 5) → a / a = 1 ===> True

-- a ≤ -5 → a / a = 1 ===> True
#testOptimize [ "DerivedNot_39" ] ∀ (a : Int), a ≤ -5 → a / a = 1 ===> True

-- 5 ≤ a → 6 ≤ b → 0 < a + b ===> True
#testOptimize [ "DerivedNot_40" ] ∀ (a b : Int), 5 ≤ a → 6 ≤ b → 0 < a + b ===> True

-- a ≤ -5 → b ≤ -6 → a + b ≤ 0 ===> True
#testOptimize [ "DerivedNot_41" ] ∀ (a b : Int), a ≤ -5 → b ≤ -6 → a + b ≤ 0 ===> True

-- ¬ (c ∨ a < 5) → 0 < a ===> True
#testOptimize [ "DerivedNot_42" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ a < 5) → 0 < a ===> True

-- ¬ (c ∨ -5 < a) → a < 0 ===> True
#testOptimize [ "DerivedNot_43" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ -5 < a) → a < 0 ===> True

-- ¬ (a < 5) → c → a = 0 ===> 4 < a → ¬ c
#testOptimize [ "DerivedNot_44" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (a < 5) → c → a = 0 ===> ∀ (a : Int) (c : Prop), 4 < a → ¬ c

-- a ≤ -5 → c → 0 ≤ a ===> a < Int.negSucc 3 → ¬ c
#testOptimize [ "DerivedNot_45" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a ≤ -5 → c → 0 ≤ a ===> ∀ (a : Int) (c : Prop), a < Int.negSucc 3 → ¬ c

-- ¬ (a < 5) → c → a < 0 ===> ¬ (a < 5) → ¬ c
#testOptimize [ "DerivedNot_46" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (a < 5) → c → a < 0 ===> ∀ (a : Int) (c : Prop), 4 < a → ¬ c

-- ¬ (a < 0) → c → 0 < a ===> Int.negSucc 0 < a → c → 0 < a  (no derivation when N ≤ 0)
#testOptimize [ "DerivedNot_47" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (a < 0) → c → 0 < a ===> ∀ (a : Int) (c : Prop), Int.negSucc 0 < a → c → 0 < a

-- ¬ (a < -5) → c → 0 < a ===> Int.negSucc 5 < a → c → 0 < a (no derivation when N ≤ 0)
#testOptimize [ "DerivedNot_48" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (a < -5) → c → 0 < a ===> ∀ (a : Int) (c : Prop), Int.negSucc 5 < a → c → 0 < a

-- ¬ (0 < a) → c → a < 0 ===> a < 1 → c → a < 0  (no derivation when N ≥ 0)
#testOptimize [ "DerivedNot_49" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (0 < a) → c → a < 0 ===> ∀ (a : Int) (c : Prop), a < 1 → c → a < 0

-- ¬ (5 < a) → c → a < 0 ===> a < 6 → c → a < 0  (no derivation when N ≥ 0)
#testOptimize [ "DerivedNot_50" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (5 < a) → c → a < 0 ===> ∀ (a : Int) (c : Prop), a < 6 → c → a < 0

-- true = x → (false = x ∨ c) → c ===> True  (`¬ (false = x)` derived from `true = x`)
#testOptimize [ "DerivedNot_51" ] ∀ (x : Bool) (c : Prop), true = x → (false = x ∨ c) → c ===> True

-- true = x → ¬ (false = x ∧ c) ===> True
#testOptimize [ "DerivedNot_52" ] ∀ (x : Bool) (c : Prop), true = x → ¬ (false = x ∧ c) ===> True

-- true = x → (false = x → c) ===> True
#testOptimize [ "DerivedNot_53" ] ∀ (x : Bool) (c : Prop), true = x → (false = x → c) ===> True

-- x → (x = false ∨ c) → c ===> True  (with Type(x) = Bool)
#testOptimize [ "DerivedNot_54" ] ∀ (x : Bool) (c : Prop), x → (x = false ∨ c) → c ===> True

-- (d ∧ true = x) → (false = x ∨ c) → c ===> True  (the hypothesis comes from a conjunction)
#testOptimize [ "DerivedNot_55" ] ∀ (x : Bool) (c d : Prop), (d ∧ true = x) → (false = x ∨ c) → c ===> True

-- false = x → (true = x ∨ c) → c ===> True  (`¬ (true = x)` derived from `false = x`)
#testOptimize [ "DerivedNot_56" ] ∀ (x : Bool) (c : Prop), false = x → (true = x ∨ c) → c ===> True

-- false = x → ¬ (true = x ∧ c) ===> True
#testOptimize [ "DerivedNot_57" ] ∀ (x : Bool) (c : Prop), false = x → ¬ (true = x ∧ c) ===> True

-- false = x → (true = x → c) ===> True
#testOptimize [ "DerivedNot_58" ] ∀ (x : Bool) (c : Prop), false = x → (true = x → c) ===> True

-- (!x) → (x = true ∨ c) → c ===> True  (with Type(x) = Bool)
#testOptimize [ "DerivedNot_59" ] ∀ (x : Bool) (c : Prop), (!x) → (x = true ∨ c) → c ===> True

-- true = x → (false = y ∨ c) → c ===> true = x → c ∨ false = y → c  (nothing is known about `y`)
#testOptimize [ "DerivedNot_60" ]
  ∀ (x y : Bool) (c : Prop), true = x → (false = y ∨ c) → c ===> ∀ (x y : Bool) (c : Prop), true = x → c ∨ false = y → c


-- ¬ (c ∨ 5 < n) → n < 6 ===> True  (Nat: `¬ (N < n)` adds `n < "N + 1"`)
#testOptimize [ "DerivedNot_61" ] ∀ (n : Nat) (c : Prop), ¬ (c ∨ 5 < n) → n < 6 ===> True

-- ¬ (c ∨ n < 5) → 4 < n ===> True  (Nat: `¬ (n < N)` adds `"N - 1" < n`)
#testOptimize [ "DerivedNot_62" ] ∀ (n : Nat) (c : Prop), ¬ (c ∨ n < 5) → 4 < n ===> True

-- ¬ (c ∨ 5 < n) → 6 < n ===> c ∨ 5 < n
-- NOTE: `6 < n` is contradicted by the derived fact `n < 6`; `¬ (c ∨ 5 < n) → False` is then
--       normalized to `c ∨ 5 < n`
#testOptimize [ "DerivedNot_63" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (c ∨ 5 < n) → 6 < n ===> ∀ (n : Nat) (c : Prop), c ∨ 5 < n

-- ¬ (c ∨ a < 5) → 4 < a ===> True  (Int: `¬ (a < N)` adds `"N - 1" < a`)
#testOptimize [ "DerivedNot_64" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ a < 5) → 4 < a ===> True

-- ¬ (c ∨ a < -5) → -6 < a ===> True
#testOptimize [ "DerivedNot_65" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ a < -5) → -6 < a ===> True

-- ¬ (c ∨ a < 0) → -1 < a ===> True
#testOptimize [ "DerivedNot_66" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ a < 0) → -1 < a ===> True

-- ¬ (c ∨ 5 < a) → a < 6 ===> True  (Int: `¬ (N < a)` adds `a < "N + 1"`)
#testOptimize [ "DerivedNot_67" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ 5 < a) → a < 6 ===> True

-- ¬ (c ∨ -5 < a) → a < -4 ===> True
#testOptimize [ "DerivedNot_68" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ -5 < a) → a < -4 ===> True

-- ¬ (c ∨ 0 < a) → a < 1 ===> True
#testOptimize [ "DerivedNot_69" ] ∀ (a : Int) (c : Prop), ¬ (c ∨ 0 < a) → a < 1 ===> True

-- ¬ (c ∨ 5 < n) → 4 < n ===> ¬ (c ∨ 5 < n) → 4 < n  (no lower bound from `¬ (5 < n)`)
#testOptimize [ "DerivedNot_70" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (c ∨ 5 < n) → 4 < n ===> ∀ (n : Nat) (c : Prop), ¬ (c ∨ 5 < n) → 4 < n

-- ¬ (c ∨ a < 5) → a < 6 ===> ¬ (c ∨ a < 5) → a < 6  (no upper bound from `¬ (a < 5)`)
#testOptimize [ "DerivedNot_71" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (c ∨ a < 5) → a < 6 ===> ∀ (a : Int) (c : Prop), ¬ (c ∨ a < Int.ofNat 5) → a < Int.ofNat 6

-- ¬ (c ∨ 5 < n) → n = 6 ===> c ∨ 5 < n  (`¬ ("N + 1" = n)`)
#testOptimize [ "DerivedNot_72" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (c ∨ 5 < n) → n = 6 ===> ∀ (n : Nat) (c : Prop), c ∨ 5 < n

-- ¬ (c ∨ 5 < n) → d → ¬ (6 = n) ===> True
#testOptimize [ "DerivedNot_73" ] ∀ (n : Nat) (c d : Prop), ¬ (c ∨ 5 < n) → d → ¬ (6 = n) ===> True

-- ¬ (c ∨ n < 5) → n = 4 ===> c ∨ n < 5  (`¬ ("N - 1" = n)`)
#testOptimize [ "DerivedNot_74" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), ¬ (c ∨ n < 5) → n = 4 ===> ∀ (n : Nat) (c : Prop), c ∨ n < 5

-- ¬ (c ∨ n < 5) → d → ¬ (4 = n) ===> True
#testOptimize [ "DerivedNot_75" ] ∀ (n : Nat) (c d : Prop), ¬ (c ∨ n < 5) → d → ¬ (4 = n) ===> True

-- ¬ (c ∨ a < 5) → a = 4 ===> c ∨ a < 5  (Int: `¬ ("N - 1" = a)`)
#testOptimize [ "DerivedNot_76" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (c ∨ a < 5) → a = 4 ===> ∀ (a : Int) (c : Prop), c ∨ a < Int.ofNat 5

-- ¬ (c ∨ a < -5) → a = -6 ===> c ∨ a < -5
#testOptimize [ "DerivedNot_77" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (c ∨ a < -5) → a = -6 ===> ∀ (a : Int) (c : Prop), c ∨ a < Int.negSucc 4

-- ¬ (c ∨ 5 < a) → a = 6 ===> c ∨ 5 < a  (Int: `¬ ("N + 1" = a)`)
#testOptimize [ "DerivedNot_78" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (c ∨ 5 < a) → a = 6 ===> ∀ (a : Int) (c : Prop), c ∨ Int.ofNat 5 < a

-- ¬ (c ∨ -5 < a) → a = -4 ===> c ∨ -5 < a
#testOptimize [ "DerivedNot_79" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), ¬ (c ∨ -5 < a) → a = -4 ===> ∀ (a : Int) (c : Prop), c ∨ Int.negSucc 4 < a

-- ¬ (c ∨ 0 < a) → d → ¬ (1 = a) ===> True
#testOptimize [ "DerivedNot_80" ] ∀ (a : Int) (c d : Prop), ¬ (c ∨ 0 < a) → d → ¬ (1 = a) ===> True

-- ¬ (c ∨ 5 < n) → d → n < 7 ===> ¬ (c ∨ 5 < n) → d → n < 7
-- NOTE: only the consequences spelled out in `addNotRelNatFacts` are derived from `¬ (5 < n)`;
--       `n < 7` would require `addRelNatFacts` to be applied to the derived fact `n < 6`
#testOptimize [ "DerivedNot_81" ] (norm-result: 1)
  ∀ (n : Nat) (c d : Prop), ¬ (c ∨ 5 < n) → d → n < 7 ===> ∀ (n : Nat) (c d : Prop), ¬ (c ∨ 5 < n) → d → n < 7


/-! ### Int relational facts (`addRelIntFacts`): when `a < b` (with Type(a) = Int)
     - `¬ (b < a)` and `¬ (a = b)` (or `¬ (b = a)`) are added
     - when `N < a`: `¬ (a < "N + 1")` and `"N - 1" < a` are added
     - when `N < a` with `N > 0`: `¬ (0 = a)`, `0 < a`, `¬ (a < 0)`, `¬ (a < 1)` and `-1 < a` are added
     - when `a < N`: `¬ ("N - 1" < a)` and `a < "N + 1"` are added
     - when `a < N` with `N < 0`: `¬ (0 = a)`, `a < 0`, `¬ (0 < a)`, `¬ (-1 < a)` and `a < 1` are added
-/

-- a < b → c → ¬ (b < a) ===> True
#testOptimize [ "DerivedRelInt_1" ] ∀ (a b : Int) (c : Prop), a < b → c → ¬ (b < a) ===> True

-- a < b → c → a ≤ b ===> True
#testOptimize [ "DerivedRelInt_2" ] ∀ (a b : Int) (c : Prop), a < b → c → a ≤ b ===> True

-- a < b → c → ¬ (a = b) ===> True
#testOptimize [ "DerivedRelInt_3" ] ∀ (a b : Int) (c : Prop), a < b → c → ¬ (a = b) ===> True

-- a < b → c → ¬ (b = a) ===> True
#testOptimize [ "DerivedRelInt_4" ] ∀ (a b : Int) (c : Prop), a < b → c → ¬ (b = a) ===> True

-- a < b → c → a ≠ b ===> True
#testOptimize [ "DerivedRelInt_5" ] ∀ (a b : Int) (c : Prop), a < b → c → a ≠ b ===> True

-- 5 < a → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedRelInt_6" ] ∀ (a : Int) (c : Prop), 5 < a → c → ¬ (0 = a) ===> True

-- 5 < a → c → 0 < a ===> True
#testOptimize [ "DerivedRelInt_7" ] ∀ (a : Int) (c : Prop), 5 < a → c → 0 < a ===> True

-- a < -5 → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedRelInt_8" ] ∀ (a : Int) (c : Prop), a < -5 → c → ¬ (0 = a) ===> True

-- a < -5 → c → a < 0 ===> True
#testOptimize [ "DerivedRelInt_9" ] ∀ (a : Int) (c : Prop), a < -5 → c → a < 0 ===> True

-- 5 < a → c → ¬ (a < 0) ===> True
#testOptimize [ "DerivedRelInt_9a" ] ∀ (a : Int) (c : Prop), 5 < a → c → ¬ (a < 0) ===> True

-- 5 < a → c → 0 ≤ a ===> True
#testOptimize [ "DerivedRelInt_9b" ] ∀ (a : Int) (c : Prop), 5 < a → c → 0 ≤ a ===> True

-- a < -5 → c → ¬ (0 < a) ===> True
#testOptimize [ "DerivedRelInt_9c" ] ∀ (a : Int) (c : Prop), a < -5 → c → ¬ (0 < a) ===> True

-- a < -5 → c → a ≤ 0 ===> True
#testOptimize [ "DerivedRelInt_9d" ] ∀ (a : Int) (c : Prop), a < -5 → c → a ≤ 0 ===> True

-- 5 < a → 6 < b → c → 0 < a + b ===> True
#testOptimize [ "DerivedRelInt_9e" ] ∀ (a b : Int) (c : Prop), 5 < a → 6 < b → c → 0 < a + b ===> True

-- a < -5 → b < -6 → c → a + b ≤ 0 ===> True
#testOptimize [ "DerivedRelInt_9f" ] ∀ (a b : Int) (c : Prop), a < -5 → b < -6 → c → a + b ≤ 0 ===> True

-- 0 < a → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedRelInt_10" ] ∀ (a : Int) (c : Prop), 0 < a → c → ¬ (0 = a) ===> True

-- a < 0 → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedRelInt_11" ] ∀ (a : Int) (c : Prop), a < 0 → c → ¬ (0 = a) ===> True

-- (a < b ∧ c) → ¬ (b < a) ===> True
#testOptimize [ "DerivedRelInt_12" ] ∀ (a b : Int) (c : Prop), (a < b ∧ c) → ¬ (b < a) ===> True

-- 3 < a → a / a = 1 ===> True
-- NOTE: `a / a = 1` requires `¬ (0 = a)`, derived from `3 < a`
#testOptimize [ "DerivedRelInt_13" ] ∀ (a : Int), 3 < a → a / a = 1 ===> True

-- a < -3 → a / a = 1 ===> True
#testOptimize [ "DerivedRelInt_14" ] ∀ (a : Int), a < -3 → a / a = 1 ===> True

-- a < b → c → b ≤ a ===> a < b → ¬ c
#testOptimize [ "DerivedRelInt_15" ] ∀ (a b : Int) (c : Prop), a < b → c → b ≤ a ===> ∀ (a b : Int) (c : Prop), a < b → ¬ c

-- a < b → c → b = a ===> a < b → ¬ c
#testOptimize [ "DerivedRelInt_16" ] ∀ (a b : Int) (c : Prop), a < b → c → b = a ===> ∀ (a b : Int) (c : Prop), a < b → ¬ c

-- a < b → c → b < a ===> a < b → ¬ c
#testOptimize [ "DerivedRelInt_17" ] ∀ (a b : Int) (c : Prop), a < b → c → b < a ===> ∀ (a b : Int) (c : Prop), a < b → ¬ c

-- 5 < a → c → a = 0 ===> 5 < a → ¬ c
#testOptimize [ "DerivedRelInt_18" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), 5 < a → c → a = 0 ===> ∀ (a : Int) (c : Prop), 5 < a → ¬ c

-- a < -5 → c → 0 ≤ a ===> a < -5 → ¬ c
#testOptimize [ "DerivedRelInt_19" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < -5 → c → 0 ≤ a ===> ∀ (a : Int) (c : Prop), a < Int.negSucc 4 → ¬ c

-- a < 0 → c → a = 0 ===> a < 0 → ¬ c
#testOptimize [ "DerivedRelInt_20" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < 0 → c → a = 0 ===> ∀ (a : Int) (c : Prop), a < 0 → ¬ c

-- -5 < a → c → ¬ (0 = a) ===> -5 < a → c → ¬ (0 = a)  (no derivation when N ≤ 0)
#testOptimize [ "DerivedRelInt_21" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), -5 < a → c → ¬ (0 = a) ===> ∀ (a : Int) (c : Prop), Int.negSucc 4 < a → c → ¬ (0 = a)

-- -5 < a → c → 0 < a ===> -5 < a → c → 0 < a  (no derivation when N ≤ 0)
#testOptimize [ "DerivedRelInt_22" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), -5 < a → c → 0 < a ===> ∀ (a : Int) (c : Prop), Int.negSucc 4 < a → c → 0 < a

-- a < 5 → c → a < 0 ===> a < 5 → c → a < 0  (no derivation when N ≥ 0)
#testOptimize [ "DerivedRelInt_23" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < 5 → c → a < 0 ===> ∀ (a : Int) (c : Prop), a < 5 → c → a < 0

-- -5 < a → c → ¬ (a < 0) ===> -5 < a → c → Int.negSucc 0 < a (no derivation when N ≤ 0)
#testOptimize [ "DerivedRelInt_24" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), -5 < a → c → ¬ (a < 0) ===>
  ∀ (a : Int) (c : Prop), Int.negSucc 4 < a → c → Int.negSucc 0 < a

-- a < 5 → c → ¬ (0 < a) ===> a < 5 → c → a < 1 (no derivation when N ≥ 0)
#testOptimize [ "DerivedRelInt_25" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < 5 → c → ¬ (0 < a) ===>
  ∀ (a : Int) (c : Prop), a < 5 → c → a < 1


-- 5 < a → c → 4 < a ===> True  (`"N - 1" < a`)
#testOptimize [ "DerivedRelInt_26" ] ∀ (a : Int) (c : Prop), 5 < a → c → 4 < a ===> True

-- -5 < a → c → -6 < a ===> True
#testOptimize [ "DerivedRelInt_27" ] ∀ (a : Int) (c : Prop), -5 < a → c → -6 < a ===> True

-- 0 < a → c → -1 < a ===> True
#testOptimize [ "DerivedRelInt_28" ] ∀ (a : Int) (c : Prop), 0 < a → c → -1 < a ===> True

-- 5 < a → c → a < 6 ===> 5 < a → ¬ c  (`¬ (a < "N + 1")`)
#testOptimize [ "DerivedRelInt_29" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), 5 < a → c → a < 6 ===> ∀ (a : Int) (c : Prop), Int.ofNat 5 < a → ¬ c

-- -5 < a → c → a < -4 ===> -5 < a → ¬ c
#testOptimize [ "DerivedRelInt_30" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), -5 < a → c → a < -4 ===> ∀ (a : Int) (c : Prop), Int.negSucc 4 < a → ¬ c

-- 5 < a → c → a < 1 ===> 5 < a → ¬ c  (`¬ (a < 1)` when `N > 0`)
#testOptimize [ "DerivedRelInt_31" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), 5 < a → c → a < 1 ===> ∀ (a : Int) (c : Prop), Int.ofNat 5 < a → ¬ c

-- 5 < a → c → -1 < a ===> True  (`-1 < a` when `N > 0`)
#testOptimize [ "DerivedRelInt_32" ] ∀ (a : Int) (c : Prop), 5 < a → c → -1 < a ===> True

-- a < 5 → c → a < 6 ===> True  (`a < "N + 1"`)
#testOptimize [ "DerivedRelInt_33" ] ∀ (a : Int) (c : Prop), a < 5 → c → a < 6 ===> True

-- a < -5 → c → a < -4 ===> True
#testOptimize [ "DerivedRelInt_34" ] ∀ (a : Int) (c : Prop), a < -5 → c → a < -4 ===> True

-- a < 0 → c → a < 1 ===> True
#testOptimize [ "DerivedRelInt_35" ] ∀ (a : Int) (c : Prop), a < 0 → c → a < 1 ===> True

-- a < 5 → c → 4 < a ===> a < 5 → ¬ c  (`¬ ("N - 1" < a)`)
#testOptimize [ "DerivedRelInt_36" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < 5 → c → 4 < a ===> ∀ (a : Int) (c : Prop), a < Int.ofNat 5 → ¬ c

-- a < -5 → c → -6 < a ===> a < -5 → ¬ c
#testOptimize [ "DerivedRelInt_37" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < -5 → c → -6 < a ===> ∀ (a : Int) (c : Prop), a < Int.negSucc 4 → ¬ c

-- a < -5 → c → -1 < a ===> a < -5 → ¬ c  (`¬ (-1 < a)` when `N < 0`)
#testOptimize [ "DerivedRelInt_38" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < -5 → c → -1 < a ===> ∀ (a : Int) (c : Prop), a < Int.negSucc 4 → ¬ c

-- a < -5 → c → a < 1 ===> True  (`a < 1` when `N < 0`)
#testOptimize [ "DerivedRelInt_39" ] ∀ (a : Int) (c : Prop), a < -5 → c → a < 1 ===> True

-- 5 < a → a ≤ 5 ===> a < 6
-- NOTE: `a ≤ 5` is normalized to `a < 6`, contradicted by `¬ (a < 6)`; `5 < a → False` is then
--       normalized to `a < 6`
#testOptimize [ "DerivedRelInt_40" ] (norm-result: 1)
  ∀ (a : Int), 5 < a → a ≤ 5 ===> ∀ (a : Int), a < Int.ofNat 6

-- 5 < a → c → 3 < a ===> 5 < a → c → 3 < a  (only the bound shifted by one is derived)
#testOptimize [ "DerivedRelInt_41" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), 5 < a → c → 3 < a ===> ∀ (a : Int) (c : Prop), Int.ofNat 5 < a → c → Int.ofNat 3 < a

-- 5 < a → c → a < 7 ===> 5 < a → c → a < 7
#testOptimize [ "DerivedRelInt_42" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), 5 < a → c → a < 7 ===> ∀ (a : Int) (c : Prop), Int.ofNat 5 < a → c → a < Int.ofNat 7

-- a < 5 → c → a < 7 ===> a < 5 → c → a < 7
#testOptimize [ "DerivedRelInt_43" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < 5 → c → a < 7 ===> ∀ (a : Int) (c : Prop), a < Int.ofNat 5 → c → a < Int.ofNat 7

-- a < 5 → c → 2 < a ===> a < 5 → c → 2 < a
#testOptimize [ "DerivedRelInt_44" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), a < 5 → c → 2 < a ===> ∀ (a : Int) (c : Prop), a < Int.ofNat 5 → c → Int.ofNat 2 < a


/-! ### Int equality facts (`addEqIntFacts`): when `a = b` (with Type(a) = Int)
     - `¬ (a < b)` and `¬ (b < a)` are added
     - when `N = a`: `a < "N + 1"` and `"N - 1" < a` are added
     - when `N = a` with `N ≠ 0`: `¬ (0 = a)` is added, as well as `0 < a` (`N > 0`) or `a < 0` (`N < 0`)
-/

-- a = b → c → ¬ (a < b) ===> True
#testOptimize [ "DerivedEqInt_1" ] ∀ (a b : Int) (c : Prop), a = b → c → ¬ (a < b) ===> True

-- a = b → c → ¬ (b < a) ===> True
#testOptimize [ "DerivedEqInt_2" ] ∀ (a b : Int) (c : Prop), a = b → c → ¬ (b < a) ===> True

-- a = b → c → a ≤ b ===> True
#testOptimize [ "DerivedEqInt_3" ] ∀ (a b : Int) (c : Prop), a = b → c → a ≤ b ===> True

-- a = b → c → b ≤ a ===> True
#testOptimize [ "DerivedEqInt_4" ] ∀ (a b : Int) (c : Prop), a = b → c → b ≤ a ===> True

-- 5 = a → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedEqInt_5" ] ∀ (a : Int) (c : Prop), 5 = a → c → ¬ (0 = a) ===> True

-- a = 5 → c → 0 < a ===> True
#testOptimize [ "DerivedEqInt_6" ] ∀ (a : Int) (c : Prop), a = 5 → c → 0 < a ===> True

-- -5 = a → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedEqInt_7" ] ∀ (a : Int) (c : Prop), -5 = a → c → ¬ (0 = a) ===> True

-- -5 = a → c → a < 0 ===> True
#testOptimize [ "DerivedEqInt_8" ] ∀ (a : Int) (c : Prop), -5 = a → c → a < 0 ===> True

-- 3 = a → a / a = 1 ===> True
#testOptimize [ "DerivedEqInt_9" ] ∀ (a : Int), 3 = a → a / a = 1 ===> True

-- a = b → c → a < b ===> a = b → ¬ c
#testOptimize [ "DerivedEqInt_10" ] ∀ (a b : Int) (c : Prop), a = b → c → a < b ===> ∀ (a b : Int) (c : Prop), a = b → ¬ c

-- 0 = a → c → ¬ (0 = a) ===> 0 = a → ¬ c
#testOptimize [ "DerivedEqInt_11" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), 0 = a → c → ¬ (0 = a) ===> ∀ (a : Int) (c : Prop), 0 = a → ¬ c

-- 0 = a → c → 0 < a ===> 0 = a → ¬ c
#testOptimize [ "DerivedEqInt_12" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop), 0 = a → c → 0 < a ===> ∀ (a : Int) (c : Prop), 0 = a → ¬ c


-- 5 = a → c → a < 6 ===> True
-- NOTE: the equality also substitutes `a` by `5` in the conclusion; the derived proof is validated
--       in section "Derived proofs"
#testOptimize [ "DerivedEqInt_13" ] ∀ (a : Int) (c : Prop), 5 = a → c → a < 6 ===> True

-- 5 = a → c → 4 < a ===> True
#testOptimize [ "DerivedEqInt_14" ] ∀ (a : Int) (c : Prop), 5 = a → c → 4 < a ===> True

-- 0 = a → c → a < 1 ===> True
#testOptimize [ "DerivedEqInt_15" ] ∀ (a : Int) (c : Prop), 0 = a → c → a < 1 ===> True

-- 0 = a → c → -1 < a ===> True
#testOptimize [ "DerivedEqInt_16" ] ∀ (a : Int) (c : Prop), 0 = a → c → -1 < a ===> True


/-! ### Nat relational facts (`addRelNatFacts`): when `a < b` (with Type(a) = Nat)
     - `¬ (b < a)`, `¬ (0 = b)`, `0 < b` and `¬ (a = b)` (or `¬ (b = a)`) are added
     - when `N < a`: `¬ (a < "N + 1")` is added, and `"N - 1" < a` when `N ≠ 0`
     - when `a < N`: `¬ ("N - 1" < a)` and `a < "N + 1"` are added
-/

-- a < b → c → ¬ (b < a) ===> True
#testOptimize [ "DerivedRelNat_1" ] ∀ (a b : Nat) (c : Prop), a < b → c → ¬ (b < a) ===> True

-- a < b → c → a ≤ b ===> True
#testOptimize [ "DerivedRelNat_2" ] ∀ (a b : Nat) (c : Prop), a < b → c → a ≤ b ===> True

-- a < b → c → ¬ (0 = b) ===> True
#testOptimize [ "DerivedRelNat_3" ] ∀ (a b : Nat) (c : Prop), a < b → c → ¬ (0 = b) ===> True

-- a < b → c → 0 < b ===> True
#testOptimize [ "DerivedRelNat_4" ] ∀ (a b : Nat) (c : Prop), a < b → c → 0 < b ===> True

-- a < b → c → b ≠ 0 ===> True
#testOptimize [ "DerivedRelNat_5" ] ∀ (a b : Nat) (c : Prop), a < b → c → b ≠ 0 ===> True

-- a < b → c → ¬ (a = b) ===> True
#testOptimize [ "DerivedRelNat_6" ] ∀ (a b : Nat) (c : Prop), a < b → c → ¬ (a = b) ===> True

-- a < b → c → ¬ (b = a) ===> True
#testOptimize [ "DerivedRelNat_7" ] ∀ (a b : Nat) (c : Prop), a < b → c → ¬ (b = a) ===> True

-- 5 < a → c → 0 < a ===> True
#testOptimize [ "DerivedRelNat_8" ] ∀ (a : Nat) (c : Prop), 5 < a → c → 0 < a ===> True

-- ¬ (c ∨ 0 = n) → 0 < n ===> True
#testOptimize [ "DerivedRelNat_9" ] ∀ (n : Nat) (c : Prop), ¬ (c ∨ 0 = n) → 0 < n ===> True

-- b < a → b % b = 0 ===> True
#testOptimize [ "DerivedRelNat_10" ] ∀ (a b : Nat), b < a → Nat.mod b b = 0 ===> True

-- 3 < a → a / a = 1 ===> True
#testOptimize [ "DerivedRelNat_11" ] ∀ (a : Nat), 3 < a → a / a = 1 ===> True

-- a < b → c → b = a ===> a < b → ¬ c
#testOptimize [ "DerivedRelNat_12" ] ∀ (a b : Nat) (c : Prop), a < b → c → b = a ===> ∀ (a b : Nat) (c : Prop), a < b → ¬ c

-- a < b → c → b < a ===> a < b → ¬ c
#testOptimize [ "DerivedRelNat_13" ] ∀ (a b : Nat) (c : Prop), a < b → c → b < a ===> ∀ (a b : Nat) (c : Prop), a < b → ¬ c

-- a < b → c → 0 < a ===> a < b → c → 0 < a  (nothing is known about `a`)
#testOptimize [ "DerivedRelNat_14" ] (norm-result: 1)
  ∀ (a b : Nat) (c : Prop), a < b → c → 0 < a ===> ∀ (a b : Nat) (c : Prop), a < b → c → 0 < a

-- a < 5 → c → ¬ (0 = a) ===> a < 5 → c → 0 < a  (nothing is known about `a`)
#testOptimize [ "DerivedRelNat_15" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop), a < 5 → c → ¬ (0 = a) ===> ∀ (a : Nat) (c : Prop), a < 5 → c → 0 < a


-- 5 < n → c → 4 < n ===> True  (`"N - 1" < n`)
#testOptimize [ "DerivedRelNat_16" ] ∀ (n : Nat) (c : Prop), 5 < n → c → 4 < n ===> True

-- 5 < n → c → n < 6 ===> 5 < n → ¬ c  (`¬ (n < "N + 1")`)
#testOptimize [ "DerivedRelNat_17" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), 5 < n → c → n < 6 ===> ∀ (n : Nat) (c : Prop), 5 < n → ¬ c

-- 0 < n → c → n < 1 ===> 0 < n → ¬ c
-- NOTE: `n < 1` is normalized to `0 = n`, contradicted by `¬ (0 = n)`
#testOptimize [ "DerivedRelNat_18" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), 0 < n → c → n < 1 ===> ∀ (n : Nat) (c : Prop), 0 < n → ¬ c

-- n < 5 → c → n < 6 ===> True  (`n < "N + 1"`)
#testOptimize [ "DerivedRelNat_19" ] ∀ (n : Nat) (c : Prop), n < 5 → c → n < 6 ===> True

-- n < 5 → c → 4 < n ===> n < 5 → ¬ c  (`¬ ("N - 1" < n)`)
#testOptimize [ "DerivedRelNat_20" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), n < 5 → c → 4 < n ===> ∀ (n : Nat) (c : Prop), n < 5 → ¬ c

-- n + m < 5 → c → n + m < 6 ===> True
#testOptimize [ "DerivedRelNat_21" ] ∀ (n m : Nat) (c : Prop), n + m < 5 → c → n + m < 6 ===> True

-- 5 < n → n ≤ 5 ===> n < 6
-- NOTE: `n ≤ 5` is normalized to `n < 6`, contradicted by `¬ (n < 6)`; `5 < n → False` is then
--       normalized to `n < 6`
#testOptimize [ "DerivedRelNat_22" ] (norm-result: 1) ∀ (n : Nat), 5 < n → n ≤ 5 ===> ∀ (n : Nat), n < 6

-- n < 5 → 5 ≤ n ===> 4 < n
-- NOTE: `5 ≤ n` is normalized to `4 < n`, contradicted by `¬ (4 < n)`; `n < 5 → False` is then
--       normalized to `4 < n`
#testOptimize [ "DerivedRelNat_23" ] (norm-result: 1) ∀ (n : Nat), n < 5 → 5 ≤ n ===> ∀ (n : Nat), 4 < n

-- 5 < n → c → 3 < n ===> 5 < n → c → 3 < n  (only the bound shifted by one is derived)
#testOptimize [ "DerivedRelNat_24" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), 5 < n → c → 3 < n ===> ∀ (n : Nat) (c : Prop), 5 < n → c → 3 < n

-- n < 5 → c → n < 7 ===> n < 5 → c → n < 7
#testOptimize [ "DerivedRelNat_25" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), n < 5 → c → n < 7 ===> ∀ (n : Nat) (c : Prop), n < 5 → c → n < 7

-- 5 < n → c → n < 7 ===> 5 < n → c → n < 7
#testOptimize [ "DerivedRelNat_26" ] (norm-result: 1)
  ∀ (n : Nat) (c : Prop), 5 < n → c → n < 7 ===> ∀ (n : Nat) (c : Prop), 5 < n → c → n < 7


/-! ### Nat equality facts (`addEqNatFacts`): when `a = b` (with Type(a) = Nat)
     - `¬ (a < b)` and `¬ (b < a)` are added
     - when `N = a`: `a < "N + 1"` is added
     - when `N = a` with `N ≠ 0`: `¬ (0 = a)`, `0 < a` and `"N - 1" < a` are added
-/

-- a = b → c → ¬ (a < b) ===> True
#testOptimize [ "DerivedEqNat_1" ] ∀ (a b : Nat) (c : Prop), a = b → c → ¬ (a < b) ===> True

-- a = b → c → ¬ (b < a) ===> True
#testOptimize [ "DerivedEqNat_2" ] ∀ (a b : Nat) (c : Prop), a = b → c → ¬ (b < a) ===> True

-- a = b → c → a ≤ b ===> True
#testOptimize [ "DerivedEqNat_3" ] ∀ (a b : Nat) (c : Prop), a = b → c → a ≤ b ===> True

-- 5 = a → c → ¬ (0 = a) ===> True
#testOptimize [ "DerivedEqNat_4" ] ∀ (a : Nat) (c : Prop), 5 = a → c → ¬ (0 = a) ===> True

-- a = 5 → c → 0 < a ===> True
#testOptimize [ "DerivedEqNat_5" ] ∀ (a : Nat) (c : Prop), a = 5 → c → 0 < a ===> True

-- ¬ (c ∨ a = b) → ¬ (a = b) ===> True
#testOptimize [ "DerivedEqNat_6" ] ∀ (a b : Nat) (c : Prop), ¬ (c ∨ a = b) → ¬ (a = b) ===> True

-- a = b → c → a < b ===> a = b → ¬ c
#testOptimize [ "DerivedEqNat_7" ] ∀ (a b : Nat) (c : Prop), a = b → c → a < b ===> ∀ (a b : Nat) (c : Prop), a = b → ¬ c

-- 0 = a → c → 0 < a ===> 0 = a → ¬ c
#testOptimize [ "DerivedEqNat_8" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop), 0 = a → c → 0 < a ===> ∀ (a : Nat) (c : Prop), 0 = a → ¬ c

-- 0 = a → c → ¬ (0 = a) ===> 0 = a → ¬ c
#testOptimize [ "DerivedEqNat_9" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop), 0 = a → c → ¬ (0 = a) ===> ∀ (a : Nat) (c : Prop), 0 = a → ¬ c


-- 5 = n → c → n < 6 ===> True
-- NOTE: the equality also substitutes `n` by `5` in the conclusion; the derived proof is validated
--       in section "Derived proofs"
#testOptimize [ "DerivedEqNat_10" ] ∀ (n : Nat) (c : Prop), 5 = n → c → n < 6 ===> True

-- 5 = n → c → 4 < n ===> True
#testOptimize [ "DerivedEqNat_11" ] ∀ (n : Nat) (c : Prop), 5 = n → c → 4 < n ===> True

-- 0 = n → c → n < 1 ===> True
#testOptimize [ "DerivedEqNat_12" ] ∀ (n : Nat) (c : Prop), 0 = n → c → n < 1 ===> True


/-! ### Dependent if-then-else facts (`addDitePropFacts`): when `if c then a else b`
     - `c → a` and `¬ c → b` are added (and `false = x → b` when `c := true = x`)
-/

-- (if x then a else b) → x → a ===> True
#testOptimize [ "DerivedDite_1" ] ∀ (a b : Prop) (x : Bool), (if x then a else b) → x → a ===> True

-- (if x then a else b) → ¬ x → b ===> True
#testOptimize [ "DerivedDite_2" ] ∀ (a b : Prop) (x : Bool), (if x then a else b) → ¬ x → b ===> True

-- (if x then a else b) → false = x → b ===> True
#testOptimize [ "DerivedDite_3" ] ∀ (a b : Prop) (x : Bool), (if x then a else b) → false = x → b ===> True

-- (if c then a else b) → c → a ===> True
#testOptimize [ "DerivedDite_4" ] ∀ (a b c : Prop) [Decidable c], (if c then a else b) → c → a ===> True

-- (if c then a else b) → ¬ c → b ===> True
#testOptimize [ "DerivedDite_5" ] ∀ (a b c : Prop) [Decidable c], (if c then a else b) → ¬ c → b ===> True


axiom fp : Nat → Prop
axiom gp : Nat → Prop

/-! ### Negated conjunction facts from a disjunction (`addNotOrFacts`): when `a ∨ b` is a hypothesis
      - `¬ a ∨ ¬ b` adds `¬ (a ∧ b)`;
      - `a ∨ ¬ b` adds `¬ (¬ a ∧ b)`;
      - `¬ a ∨ b` adds `¬ (a ∧ ¬ b)`;
      - `a ∨ b` adds `¬ (¬ a ∧ ¬ b)`.
    The operands of the hypothesis and of the derived fact are both ordered by the normalizer (the
    `_comm` lemmas are used when the orders differ), so the derived fact is found whatever the order
    in which the conjunction is written. -/

-- (¬ a ∨ ¬ b) → ¬ (a ∧ b) ===> True
#testOptimize [ "DerivedOrNotAnd_1" ] ∀ (a b : Prop), (¬ a ∨ ¬ b) → ¬ (a ∧ b) ===> True

-- (¬ a ∨ ¬ b) → (a ∧ b) → c ===> True
#testOptimize [ "DerivedOrNotAnd_2" ] ∀ (a b c : Prop), (¬ a ∨ ¬ b) → (a ∧ b) → c ===> True

-- (¬ a ∨ ¬ b) → ((a ∧ b) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_3" ] ∀ (a b c : Prop), (¬ a ∨ ¬ b) → ((a ∧ b) ∨ c) → c ===> True

-- (¬ b ∨ ¬ a) → ((a ∧ b) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_4" ] ∀ (a b c : Prop), (¬ b ∨ ¬ a) → ((a ∧ b) ∨ c) → c ===> True

-- (¬ a ∨ ¬ b) → ((b ∧ a) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_5" ] ∀ (a b c : Prop), (¬ a ∨ ¬ b) → ((b ∧ a) ∨ c) → c ===> True

-- (¬ a ∨ ¬ b) → ¬ ((a ∧ b) ∧ c) ===> True
#testOptimize [ "DerivedOrNotAnd_6" ] ∀ (a b c : Prop), (¬ a ∨ ¬ b) → ¬ ((a ∧ b) ∧ c) ===> True

-- (¬ a ∨ ¬ b) → (if a ∧ b then t else e) = e ===> True
#testOptimize [ "DerivedOrNotAnd_7" ]
  ∀ (a b : Prop) [Decidable a] [Decidable b] (t e : Nat), (¬ a ∨ ¬ b) → (if a ∧ b then t else e) = e ===> True

-- ((¬ a ∨ ¬ b) ∧ d) → ((a ∧ b) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_8" ] ∀ (a b c d : Prop), ((¬ a ∨ ¬ b) ∧ d) → ((a ∧ b) ∨ c) → c ===> True

-- (¬ fp x ∨ ¬ c) → ((fp x ∧ c) ∨ d) → d ===> True
#testOptimize [ "DerivedOrNotAnd_9" ] ∀ (x : Nat) (c d : Prop), (¬ fp x ∨ ¬ c) → ((fp x ∧ c) ∨ d) → d ===> True

-- (¬ fp x ∨ ¬ gp y) → ((gp y ∧ fp x) ∨ d) → d ===> True
#testOptimize [ "DerivedOrNotAnd_10" ] ∀ (x y : Nat) (d : Prop), (¬ fp x ∨ ¬ gp y) → ((gp y ∧ fp x) ∨ d) → d ===> True

-- (a ∨ ¬ b) → ¬ (b ∧ ¬ a) ===> True
#testOptimize [ "DerivedOrNotAnd_11" ] ∀ (a b : Prop), (a ∨ ¬ b) → ¬ (b ∧ ¬ a) ===> True

-- (a ∨ ¬ b) → ((b ∧ ¬ a) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_12" ] ∀ (a b c : Prop), (a ∨ ¬ b) → ((b ∧ ¬ a) ∨ c) → c ===> True

-- (¬ b ∨ a) → ((¬ a ∧ b) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_13" ] ∀ (a b c : Prop), (¬ b ∨ a) → ((¬ a ∧ b) ∨ c) → c ===> True

-- (a ∨ ¬ b) → (b ∧ ¬ a) → c ===> True
#testOptimize [ "DerivedOrNotAnd_14" ] ∀ (a b c : Prop), (a ∨ ¬ b) → (b ∧ ¬ a) → c ===> True

-- (a ∨ ¬ b) → ¬ ((b ∧ ¬ a) ∧ c) ===> True
#testOptimize [ "DerivedOrNotAnd_15" ] ∀ (a b c : Prop), (a ∨ ¬ b) → ¬ ((b ∧ ¬ a) ∧ c) ===> True

-- (a ∨ ¬ b) → (if b ∧ ¬ a then t else e) = e ===> True
#testOptimize [ "DerivedOrNotAnd_16" ]
  ∀ (a b : Prop) [Decidable a] [Decidable b] (t e : Nat), (a ∨ ¬ b) → (if b ∧ ¬ a then t else e) = e ===> True

-- (a ∨ b) → ((¬ a ∧ ¬ b) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_17" ] ∀ (a b c : Prop), (a ∨ b) → ((¬ a ∧ ¬ b) ∨ c) → c ===> True

-- (a ∨ b) → ((¬ b ∧ ¬ a) ∨ c) → c ===> True
#testOptimize [ "DerivedOrNotAnd_18" ] ∀ (a b c : Prop), (a ∨ b) → ((¬ b ∧ ¬ a) ∨ c) → c ===> True

-- (a ∨ b) → (¬ a ∧ ¬ b) → c ===> True
#testOptimize [ "DerivedOrNotAnd_19" ] ∀ (a b c : Prop), (a ∨ b) → (¬ a ∧ ¬ b) → c ===> True

-- (a ∨ b) → ¬ ((¬ a ∧ ¬ b) ∧ c) ===> True
#testOptimize [ "DerivedOrNotAnd_20" ] ∀ (a b c : Prop), (a ∨ b) → ¬ ((¬ a ∧ ¬ b) ∧ c) ===> True

-- (a ∨ b) → (if ¬ a ∧ ¬ b then t else e) = e ===> True
#testOptimize [ "DerivedOrNotAnd_21" ]
  ∀ (a b : Prop) [Decidable a] [Decidable b] (t e : Nat), (a ∨ b) → (if ¬ a ∧ ¬ b then t else e) = e ===> True

-- (fp x ∨ c) → ((¬ fp x ∧ ¬ c) ∨ d) → d ===> True
#testOptimize [ "DerivedOrNotAnd_22" ] ∀ (x : Nat) (c d : Prop), (fp x ∨ c) → ((¬ fp x ∧ ¬ c) ∨ d) → d ===> True

-- (fp x ∨ gp y) → ((¬ gp y ∧ ¬ fp x) ∨ d) → d ===> True
#testOptimize [ "DerivedOrNotAnd_23" ] ∀ (x y : Nat) (d : Prop), (fp x ∨ gp y) → ((¬ gp y ∧ ¬ fp x) ∨ d) → d ===> True

-- (¬ a ∨ ¬ b) → ((a ∧ c) ∨ c) → c ===> (¬ a ∨ ¬ b) → (c ∨ (a ∧ c)) → c
#testOptimize [ "DerivedOrNotAnd_24" ]
  ∀ (a b c : Prop), (¬ a ∨ ¬ b) → ((a ∧ c) ∨ c) → c ===> ∀ (a b c : Prop), (¬ a ∨ ¬ b) → (c ∨ (a ∧ c)) → c

-- (a ∨ ¬ b) → ((a ∧ ¬ b) ∨ c) → c ===> (a ∨ ¬ b) → (c ∨ (a ∧ ¬ b)) → c
#testOptimize [ "DerivedOrNotAnd_25" ]
  ∀ (a b c : Prop), (a ∨ ¬ b) → ((a ∧ ¬ b) ∨ c) → c ===> ∀ (a b c : Prop), (a ∨ ¬ b) → (c ∨ (a ∧ ¬ b)) → c

-- (a ∨ b) → ((¬ a ∧ b) ∨ c) → c ===> (a ∨ b) → (c ∨ (b ∧ ¬ a)) → c
#testOptimize [ "DerivedOrNotAnd_26" ]
  ∀ (a b c : Prop), (a ∨ b) → ((¬ a ∧ b) ∨ c) → c ===> ∀ (a b c : Prop), (a ∨ b) → (c ∨ (b ∧ ¬ a)) → c

/-! The hypothesis `fp x ∨ ¬ c` is normalized to `¬ c ∨ fp x` (the negated operand comes first when
    the other operand is an application whose head sorts after `Not`): the fact `¬ (c ∧ ¬ fp x)`
    is derived by the `¬ a ∨ b` case. -/

-- (fp x ∨ ¬ c) → ¬ (c ∧ ¬ fp x) ===> True
#testOptimize [ "DerivedOrNotAnd_27" ] ∀ (x : Nat) (c : Prop), (fp x ∨ ¬ c) → ¬ (c ∧ ¬ fp x) ===> True

-- (fp x ∨ ¬ c) → ((c ∧ ¬ fp x) ∨ d) → d ===> True
#testOptimize [ "DerivedOrNotAnd_28" ] ∀ (x : Nat) (c d : Prop), (fp x ∨ ¬ c) → ((c ∧ ¬ fp x) ∨ d) → d ===> True

-- (fp x ∨ ¬ c) → (if c ∧ ¬ fp x then t else e) = e ===> True
#testOptimize [ "DerivedOrNotAnd_29" ]
  ∀ (x : Nat) (c : Prop) [Decidable c] [Decidable (fp x)] (t e : Nat),
    (fp x ∨ ¬ c) → (if c ∧ ¬ fp x then t else e) = e ===> True

-- (fp x ∨ ¬ gp y) → ((gp y ∧ ¬ fp x) ∨ d) → d ===> True
#testOptimize [ "DerivedOrNotAnd_30" ] ∀ (x y : Nat) (d : Prop), (fp x ∨ ¬ gp y) → ((gp y ∧ ¬ fp x) ∨ d) → d ===> True

-- (¬ gp y ∨ fp x) → ((¬ fp x ∧ gp y) ∨ d) → d ===> True
#testOptimize [ "DerivedOrNotAnd_31" ] ∀ (x y : Nat) (d : Prop), (¬ gp y ∨ fp x) → ((¬ fp x ∧ gp y) ∨ d) → d ===> True


/-! ### Negated disjunction facts from a conjunction (`addNotAndFacts`): when `a ∧ b` is a hypothesis
      - `¬ a ∧ ¬ b` adds `¬ (a ∨ b)`;
      - `a ∧ ¬ b` adds `¬ (¬ a ∨ b)`;
      - `¬ a ∧ b` adds `¬ (a ∨ ¬ b)`;
      - `a ∧ b` adds `¬ (¬ a ∨ ¬ b)`.
    These facts are not observable at the level of the facts: both operands of the conjunction are
    added to the hypothesis map, so that the disjunction is already reduced to `False`. They are
    observable through the proofs they carry (`DerivedProofAndNotOr_1` to `DerivedProofAndNotOr_13`),
    including for a conjunction nested in a conjunction. -/


/-! ### Derived proofs

When a derived fact is used to reduce a dependent `if`, the proof of the derived fact is
substituted for the bound hypothesis in the selected branch. The expected terms below spell out the
proof terms built by `addHypotheses`, so that both the derivation and the shape of the proof are
validated (an ill-typed proof would not match the type-checked expected term).
-/

/-! Conjunction / negated disjunction. -/

-- p ∧ q → (if h : p then f h else g) = g ===> g = f (And.left p q h)
#testOptimize [ "DerivedProofAnd_1" ]
  ∀ (p q : Prop) [Decidable p] (f : p → Nat) (g : Nat), p ∧ q → (if h : p then f h else g) = g ===>
  ∀ (p q : Prop) (f : p → Nat) (g : Nat) (h : p ∧ q), g = f (@And.left p q h)

-- p ∧ q → (if h : q then f h else g) = g ===> g = f (And.right p q h)
#testOptimize [ "DerivedProofAnd_2" ]
  ∀ (p q : Prop) [Decidable q] (f : q → Nat) (g : Nat), p ∧ q → (if h : q then f h else g) = g ===>
  ∀ (p q : Prop) (f : q → Nat) (g : Nat) (h : p ∧ q), g = f (@And.right p q h)

-- ¬ (p ∨ q) → (if h : ¬ p then f h else g) = g ===> g = f (And.left (¬ p) (¬ q) (and_not_from_not_or p q h))
#testOptimize [ "DerivedProofNotOr_1" ]
  ∀ (p q : Prop) [Decidable p] (f : ¬ p → Nat) (g : Nat), ¬ (p ∨ q) → (if h : ¬ p then f h else g) = g ===>
  ∀ (p q : Prop) (f : ¬ p → Nat) (g : Nat) (h : ¬ (p ∨ q)),
    g = f (@And.left (¬ p) (¬ q) (@Blaster.and_not_from_not_or p q h))

-- ¬ (p ∨ q) → (if h : ¬ q then f h else g) = g ===> g = f (And.right (¬ p) (¬ q) (and_not_from_not_or p q h))
#testOptimize [ "DerivedProofNotOr_2" ]
  ∀ (p q : Prop) [Decidable q] (f : ¬ q → Nat) (g : Nat), ¬ (p ∨ q) → (if h : ¬ q then f h else g) = g ===>
  ∀ (p q : Prop) (f : ¬ q → Nat) (g : Nat) (h : ¬ (p ∨ q)),
    g = f (@And.right (¬ p) (¬ q) (@Blaster.and_not_from_not_or p q h))

/-! Negation facts (the negated hypothesis is obtained from a negated disjunction, so that it is not
    normalized before being added to the hypothesis map). -/

-- ¬ (q ∨ ¬ p) → (if h : p then f h else g) = g ===> g = f (not_not_cancel p _)
#testOptimize [ "DerivedProofNot_1" ]
  ∀ (p q : Prop) [Decidable p] (f : p → Nat) (g : Nat), ¬ (q ∨ ¬ p) → (if h : p then f h else g) = g ===>
  ∀ (p q : Prop) (f : p → Nat) (g : Nat) (h : ¬ (q ∨ ¬ p)),
    g = f (@Blaster.not_not_cancel p (@And.right (¬ q) (¬ ¬ p) (@Blaster.and_not_from_not_or q (¬ p) h)))

-- ¬ (c ∨ false = x) → (if h : true = x then f h else g) = g ===> g = f (true_eq_of_not_false_eq x _)
#testOptimize [ "DerivedProofNot_2" ]
  ∀ (x : Bool) (c : Prop) (f : true = x → Nat) (g : Nat), ¬ (c ∨ false = x) → (if h : true = x then f h else g) = g ===>
  ∀ (x : Bool) (c : Prop) (f : true = x → Nat) (g : Nat) (h : ¬ (c ∨ false = x)),
    g = f (@Blaster.true_eq_of_not_false_eq x
            (@And.right (¬ c) (¬ (false = x)) (@Blaster.and_not_from_not_or c (false = x) h)))

-- ¬ (c ∨ true = x) → (if h : false = x then f h else g) = g ===> g = f (false_eq_of_not_true_eq x _)
#testOptimize [ "DerivedProofNot_3" ]
  ∀ (x : Bool) (c : Prop) (f : false = x → Nat) (g : Nat), ¬ (c ∨ true = x) → (if h : false = x then f h else g) = g ===>
  ∀ (x : Bool) (c : Prop) (f : false = x → Nat) (g : Nat) (h : ¬ (c ∨ true = x)),
    g = f (@Blaster.false_eq_of_not_true_eq x
            (@And.right (¬ c) (¬ (true = x)) (@Blaster.and_not_from_not_or c (true = x) h)))

-- ¬ (c ∨ 0 = a) → (if h : 0 < a then f h else g) = g ===> g = f (nat_zero_lt_of_not_zero_eq a _)
#testOptimize [ "DerivedProofNot_4" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop) (f : 0 < a → Nat) (g : Nat), ¬ (c ∨ 0 = a) → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Nat) (c : Prop) (f : 0 < a → Nat) (g : Nat) (h : ¬ (c ∨ 0 = a)),
    g = f (@Blaster.nat_zero_lt_of_not_zero_eq a
            (@And.right (¬ c) (¬ (0 = a)) (@Blaster.and_not_from_not_or c (0 = a) h)))

-- ¬ (c ∨ 0 < a) → (if h : 0 = a then f h else g) = g ===> g = f (nat_zero_eq_of_not_zero_lt a _)
#testOptimize [ "DerivedProofNot_5" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop) (f : 0 = a → Nat) (g : Nat), ¬ (c ∨ 0 < a) → (if h : 0 = a then f h else g) = g ===>
  ∀ (a : Nat) (c : Prop) (f : 0 = a → Nat) (g : Nat) (h : ¬ (c ∨ 0 < a)),
    g = f (@Blaster.nat_zero_eq_of_not_zero_lt a
            (@And.right (¬ c) (¬ (0 < a)) (@Blaster.and_not_from_not_or c (0 < a) h)))

-- ¬ (a < 5) → (if h : 0 < a then f h else g) = g ===> g = f (nat_zero_lt_of_lt 4 a h)
#testOptimize [ "DerivedProofNot_6" ] (norm-result: 1)
  ∀ (a : Nat) (f : 0 < a → Nat) (g : Nat), ¬ (a < 5) → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Nat) (f : 0 < a → Nat) (g : Nat) (h : 4 < a),
    g = f (@Blaster.nat_zero_lt_of_lt 4 a h)

-- 5 ≤ a → (if h : ¬ (0 = a) then f h else g) = g ===> g = f (@Blaster.nat_zero_lt_of_lt 4 a h)
#testOptimize [ "DerivedProofNot_7" ] (norm-result: 1)
  ∀ (a : Nat) (f : ¬ (0 = a) → Nat) (g : Nat), 5 ≤ a → (if h : ¬ (0 = a) then f h else g) = g ===>
  ∀ (a : Nat) (f : 0 < a → Nat) (g : Nat) (h : 4 < a),
    g = f (@Blaster.nat_zero_lt_of_lt 4 a h)

-- ¬ (c ∨ a < 5) → (if h : 0 < a then f h else g) = g ===> g = f (nat_zero_lt_of_not_lt_neq a 5 _ (of_decide_eq_true ..))
#testOptimize [ "DerivedProofNot_8" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop) (f : 0 < a → Nat) (g : Nat), ¬ (c ∨ a < 5) → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Nat) (c : Prop) (f : 0 < a → Nat) (g : Nat) (h : ¬ (c ∨ a < 5)),
    g = f (@Blaster.nat_zero_lt_of_not_lt_neq a 5
            (@And.right (¬ c) (¬ (a < 5)) (@Blaster.and_not_from_not_or c (a < 5) h))
            (@of_decide_eq_true (¬ ((0 : Nat) = 5))
              (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))
              (@rfl Bool (@decide (¬ ((0 : Nat) = 5)) (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))))))

-- ¬ (a < 5) → (if h : 0 < a then f h else g) = g ===> g = f (Int.lt_trans 0 4 a (of_decide_eq_true ..))
#testOptimize [ "DerivedProofNot_9" ] (norm-result: 1)
  ∀ (a : Int) (f : 0 < a → Int) (g : Int), ¬ (a < 5) → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Int) (f : 0 < a → Int) (g : Int) (h : 4 < a),
    g = f (@Int.lt_trans 0 4 a
            (@of_decide_eq_true ((0 : Int) < 4) (Int.decLt 0 4)
              (@rfl Bool (@decide ((0 : Int) < 4) (Int.decLt 0 4))))
            h)

-- 5 ≤ a → (if h : ¬ (0 = a) then f h else g) = g ===> g = f (int_not_zero_eq_of_lt_zero_lt 4 a h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofNot_10" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int), 5 ≤ a → (if h : ¬ (0 = a) then f h else g) = g ===>
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int) (h : 4 < a),
    g = f (@Blaster.int_not_zero_eq_of_lt_zero_lt 4 a h
              (@of_decide_eq_true ((0 : Int) < 4) (Int.decLt 0 4)
                (@rfl Bool (@decide ((0 : Int) < 4) (Int.decLt 0 4)))))

-- ¬ (a < 5) → (if h : ¬ (a < 0) then f h else g) = g ===> g = f (int_sub_one_lt_of_not_lt a 0 (int_not_lt_of_lt 0 a ...))
#testOptimize [ "DerivedProofNot_11" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (a < 0) → Int) (g : Int), ¬ (a < 5) → (if h : ¬ (a < 0) then f h else g) = g ===>
  ∀ (a : Int) (f : Int.negSucc 0 < a → Int) (g : Int) (h : 4 < a),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a 0
            (@Blaster.int_not_lt_of_lt 0 a
              (@Int.lt_trans 0 4 a
                (@of_decide_eq_true ((0 : Int) < 4) (Int.decLt 0 4)
                 (@rfl Bool (@decide ((0 : Int) < 4) (Int.decLt 0 4))))
              h)))

-- ¬ (-5 < a) → (if h : a < 0 then f h else g) = g ===> g = f (Int.lt_trans a (-4) 0 h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofNot_12" ] (norm-result: 1)
  ∀ (a : Int) (f : a < 0 → Int) (g : Int), ¬ (-5 < a) → (if h : a < 0 then f h else g) = g ===>
  ∀ (a : Int) (f : a < 0 → Int) (g : Int) (h : a < Int.negSucc 3),
    g = f (@Int.lt_trans a (Int.negSucc 3) 0 h
             (@of_decide_eq_true ((Int.negSucc 3) < 0) (Int.decLt (Int.negSucc 3) 0)
                 (@rfl Bool (@decide ((Int.negSucc 3) < 0) (Int.decLt (Int.negSucc 3) 0)))))

-- a ≤ -5 → (if h : ¬ (0 = a) then f h else g) = g ===> g = f (int_not_zero_eq_of_lt_lt_zero a (-3) (of_decide_eq_true ...))
#testOptimize [ "DerivedProofNot_13" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int), a ≤ -5 → (if h : ¬ (0 = a) then f h else g) = g ===>
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int) (h : a < Int.negSucc 3),
    g = f (@Blaster.int_not_zero_eq_of_lt_lt_zero a (Int.negSucc 3) h
              (@of_decide_eq_true (Int.negSucc 3 < 0) (Int.decLt (Int.negSucc 3) 0)
                (@rfl Bool (@decide (Int.negSucc 3 < 0) (Int.decLt (Int.negSucc 3) 0)))))

-- ¬ (-5 < a) → (if h : ¬ (0 < a) then f h else g) = g ===>
-- g = f (int_lt_add_one_of_not_lt 0 a (int_not_lt_of_lt a 0 (Int.lt_trans a (-3) 0 h (of_decide_eq_true ...))))
#testOptimize [ "DerivedProofNot_14" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (0 < a) → Int) (g : Int), ¬ (-5 < a) → (if h : ¬ (0 < a) then f h else g) = g ===>
  ∀ (a : Int) (f : a < 1 → Int) (g : Int) (h : a < Int.negSucc 3),
    g = f (@Blaster.int_lt_add_one_of_not_lt 0 a
            (@Blaster.int_not_lt_of_lt a 0
              (@Int.lt_trans a (Int.negSucc 3) 0 h
                (@of_decide_eq_true (Int.negSucc 3 < 0) (Int.decLt (Int.negSucc 3) 0)
                 (@rfl Bool (@decide (Int.negSucc 3 < 0) (Int.decLt (Int.negSucc 3) 0)))))))


-- ¬ (c ∨ a < 5) → (if h : 0 < a then f h else g) = g ===> g = f (int_zero_lt_of_nlt_zero_lt a 5 _ (of_decide_eq_true ..))
#testOptimize [ "DerivedProofNot_15" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop) (f : 0 < a → Int) (g : Int), ¬ (c ∨ a < 5) → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Int) (c : Prop) (f : 0 < a → Int) (g : Int) (h : ¬ (c ∨ a < 5)),
    g = f (@Blaster.int_zero_lt_of_nlt_zero_lt a 5
            (@And.right (¬ c) (¬ (a < 5)) (@Blaster.and_not_from_not_or c (a < 5) h))
            (@of_decide_eq_true ((0 : Int) < 5) (Int.decLt 0 5)
              (@rfl Bool (@decide ((0 : Int) < 5) (Int.decLt 0 5)))))

/-! Bool facts: the derived facts `¬ (false = x)` / `¬ (true = x)` are looked up when a proof of the
    declared (non-normalized) type of a parameter is needed. -/

axiom kb : (x : Bool) → ¬ (false = x) → Nat
axiom kb' : (x : Bool) → ¬ (true = x) → Nat

-- true = x → kb x h = 0 ===> 0 = kb x (not_false_eq_of_true_eq x h)
#testOptimize [ "DerivedProofNot_16" ] (norm-result: 1)
  ∀ (x : Bool) (h : ¬ (false = x)), true = x → kb x h = 0 ===>
  ∀ (x : Bool) (h : true = x), 0 = kb x (@Blaster.not_false_eq_of_true_eq x h)

-- false = x → kb' x h = 0 ===> 0 = kb' x (not_true_eq_of_false_eq x h)
#testOptimize [ "DerivedProofNot_17" ] (norm-result: 1)
  ∀ (x : Bool) (h : ¬ (true = x)), false = x → kb' x h = 0 ===>
  ∀ (x : Bool) (h : false = x), 0 = kb' x (@Blaster.not_true_eq_of_false_eq x h)

-- x → kb x h = 0 ===> 0 = kb x (not_false_eq_of_true_eq x h)  (with Type(x) = Bool)
#testOptimize [ "DerivedProofNot_18" ] (norm-result: 1)
  ∀ (x : Bool) (h : ¬ (false = x)), x → kb x h = 0 ===>
  ∀ (x : Bool) (h : true = x), 0 = kb x (@Blaster.not_false_eq_of_true_eq x h)

-- (c ∧ true = x) → kb x h = 0 ===> c → 0 = kb x (not_false_eq_of_true_eq x h)
#testOptimize [ "DerivedProofNot_19" ] (norm-result: 1)
  ∀ (x : Bool) (h : ¬ (false = x)) (c : Prop), (c ∧ true = x) → kb x h = 0 ===>
  ∀ (x : Bool) (h : true = x) (c : Prop), c → 0 = kb x (@Blaster.not_false_eq_of_true_eq x h)

/-! Nat relational / equality facts. -/

-- a < b → (if h : 0 < b then f h else g) = g ===> g = f (nat_zero_lt_of_lt a b h)
#testOptimize [ "DerivedProofRelNat_1" ] (norm-result: 1)
  ∀ (a b : Nat) (f : 0 < b → Nat) (g : Nat), a < b → (if h : 0 < b then f h else g) = g ===>
  ∀ (a b : Nat) (f : 0 < b → Nat) (g : Nat) (h : a < b), g = f (@Blaster.nat_zero_lt_of_lt a b h)

-- a < b → (if h : ¬ (0 = b) then f h else g) = g ===> g = f (nat_zero_lt_of_lt a b h)
-- NOTE: the condition `¬ (0 = b)` is normalized to `0 < b`
#testOptimize [ "DerivedProofRelNat_2" ] (norm-result: 1)
  ∀ (a b : Nat) (f : ¬ (0 = b) → Nat) (g : Nat), a < b → (if h : ¬ (0 = b) then f h else g) = g ===>
  ∀ (a b : Nat) (f : 0 < b → Nat) (g : Nat) (h : a < b), g = f (@Blaster.nat_zero_lt_of_lt a b h)

-- a < b → (if h : ¬ (b < a) then f h else g) = g ===> g = f (nat_not_lt_of_lt a b h)
#testOptimize [ "DerivedProofRelNat_3" ]
  ∀ (a b : Nat) (f : ¬ (b < a) → Nat) (g : Nat), a < b → (if h : ¬ (b < a) then f h else g) = g ===>
  ∀ (a b : Nat) (f : ¬ (b < a) → Nat) (g : Nat) (h : a < b), g = f (@Blaster.nat_not_lt_of_lt a b h)

-- a < b → (if h : ¬ (a = b) then f h else g) = g ===> g = f (nat_not_eq_of_lt_left a b h)
#testOptimize [ "DerivedProofRelNat_4" ]
  ∀ (a b : Nat) (f : ¬ (a = b) → Nat) (g : Nat), a < b → (if h : ¬ (a = b) then f h else g) = g ===>
  ∀ (a b : Nat) (f : ¬ (a = b) → Nat) (g : Nat) (h : a < b), g = f (@Blaster.nat_not_eq_of_lt_left a b h)

-- b < a → (if h : ¬ (a = b) then f h else g) = g ===> g = f (nat_not_eq_of_lt_left_sym b a h)
#testOptimize [ "DerivedProofRelNat_5" ]
  ∀ (a b : Nat) (f : ¬ (a = b) → Nat) (g : Nat), b < a → (if h : ¬ (a = b) then f h else g) = g ===>
  ∀ (a b : Nat) (f : ¬ (a = b) → Nat) (g : Nat) (h : b < a), g = f (@Blaster.nat_not_eq_of_lt_left_sym b a h)

-- a = b → (if h : ¬ (a < b) then f h else g) = g ===> g = f (nat_not_lt_left_of_eq a b h)
#testOptimize [ "DerivedProofEqNat_1" ]
  ∀ (a b : Nat) (f : ¬ (a < b) → Nat) (g : Nat), a = b → (if h : ¬ (a < b) then f h else g) = g ===>
  ∀ (a b : Nat) (f : ¬ (a < b) → Nat) (g : Nat) (h : a = b), g = f (@Blaster.nat_not_lt_left_of_eq a b h)

-- a = b → (if h : ¬ (b < a) then f h else g) = g ===> g = f (nat_not_lt_right_of_eq a b h)
#testOptimize [ "DerivedProofEqNat_2" ]
  ∀ (a b : Nat) (f : ¬ (b < a) → Nat) (g : Nat), a = b → (if h : ¬ (b < a) then f h else g) = g ===>
  ∀ (a b : Nat) (f : ¬ (b < a) → Nat) (g : Nat) (h : a = b), g = f (@Blaster.nat_not_lt_right_of_eq a b h)

-- 5 = a → (if h : 0 < a then f h else g) = g ===> g = f (nat_zero_lt_of_eq_neq 5 a h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofEqNat_3" ] (norm-result: 1)
  ∀ (a : Nat) (f : 0 < a → Nat) (g : Nat), 5 = a → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Nat) (f : 0 < a → Nat) (g : Nat) (h : 5 = a),
    g = f (@Blaster.nat_zero_lt_of_eq_neq 5 a h
            (@of_decide_eq_true (¬ ((0 : Nat) = 5))
              (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))
              (@rfl Bool (@decide (¬ ((0 : Nat) = 5)) (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))))))

-- 5 < a → (if h : 4 < a then f h else g) = g ===> g = f (nat_sub_one_lt_of_not_lt a 5 (of_decide_eq_true ..) (nat_not_lt_of_lt 5 a h))
#testOptimize [ "DerivedProofRelNat_6" ] (norm-result: 1)
  ∀ (a : Nat) (f : 4 < a → Nat) (g : Nat), 5 < a → (if h : 4 < a then f h else g) = g ===>
  ∀ (a : Nat) (f : 4 < a → Nat) (g : Nat) (h : 5 < a),
    g = f (@Blaster.nat_sub_one_lt_of_not_lt a 5
            (@of_decide_eq_true (¬ ((0 : Nat) = 5))
              (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))
              (@rfl Bool (@decide (¬ ((0 : Nat) = 5)) (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5)))))
            (@Blaster.nat_not_lt_of_lt 5 a h))

-- a < 5 → (if h : a < 6 then f h else g) = g ===> g = f (nat_lt_add_one_of_not_lt 5 a (nat_not_lt_of_lt a 5 h))
#testOptimize [ "DerivedProofRelNat_7" ] (norm-result: 1)
  ∀ (a : Nat) (f : a < 6 → Nat) (g : Nat), a < 5 → (if h : a < 6 then f h else g) = g ===>
  ∀ (a : Nat) (f : a < 6 → Nat) (g : Nat) (h : a < 5),
    g = f (@Blaster.nat_lt_add_one_of_not_lt 5 a (@Blaster.nat_not_lt_of_lt a 5 h))

-- ¬ (c ∨ 5 < a) → (if h : a < 6 then f h else g) = g ===> g = f (nat_lt_add_one_of_not_lt 5 a (And.right _ _ (and_not_from_not_or c (5 < a) h)))
#testOptimize [ "DerivedProofRelNat_8" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop) (f : a < 6 → Nat) (g : Nat), ¬ (c ∨ 5 < a) → (if h : a < 6 then f h else g) = g ===>
  ∀ (a : Nat) (c : Prop) (f : a < 6 → Nat) (g : Nat) (h : ¬ (c ∨ 5 < a)),
    g = f (@Blaster.nat_lt_add_one_of_not_lt 5 a
            (@And.right (¬ c) (¬ (5 < a)) (@Blaster.and_not_from_not_or c (5 < a) h)))

-- ¬ (c ∨ a < 5) → (if h : 4 < a then f h else g) = g ===>
-- g = f (nat_sub_one_lt_of_not_lt a 5 (of_decide_eq_true ..) (And.right _ _ (and_not_from_not_or c (a < 5) h)))
#testOptimize [ "DerivedProofRelNat_9" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop) (f : 4 < a → Nat) (g : Nat), ¬ (c ∨ a < 5) → (if h : 4 < a then f h else g) = g ===>
  ∀ (a : Nat) (c : Prop) (f : 4 < a → Nat) (g : Nat) (h : ¬ (c ∨ a < 5)),
    g = f (@Blaster.nat_sub_one_lt_of_not_lt a 5
            (@of_decide_eq_true (¬ ((0 : Nat) = 5))
              (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))
              (@rfl Bool (@decide (¬ ((0 : Nat) = 5)) (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5)))))
            (@And.right (¬ c) (¬ (a < 5)) (@Blaster.and_not_from_not_or c (a < 5) h)))

-- ¬ (c ∨ 5 < a) → (if h : ¬ (6 = a) then f h else g) = g ===>
-- g = f (nat_not_eq_of_lt_left_sym a 6 (nat_lt_add_one_of_not_lt 5 a (And.right _ _ (and_not_from_not_or c (5 < a) h))))
#testOptimize [ "DerivedProofRelNat_10" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop) (f : ¬ (6 = a) → Nat) (g : Nat), ¬ (c ∨ 5 < a) → (if h : ¬ (6 = a) then f h else g) = g ===>
  ∀ (a : Nat) (c : Prop) (f : ¬ (6 = a) → Nat) (g : Nat) (h : ¬ (c ∨ 5 < a)),
    g = f (@Blaster.nat_not_eq_of_lt_left_sym a 6
            (@Blaster.nat_lt_add_one_of_not_lt 5 a
              (@And.right (¬ c) (¬ (5 < a)) (@Blaster.and_not_from_not_or c (5 < a) h))))

-- ¬ (c ∨ a < 5) → (if h : ¬ (4 = a) then f h else g) = g ===>
-- g = f (nat_not_eq_of_lt_left 4 a (nat_sub_one_lt_of_not_lt a 5 (of_decide_eq_true ..) (And.right _ _ (and_not_from_not_or c (a < 5) h))))
#testOptimize [ "DerivedProofRelNat_11" ] (norm-result: 1)
  ∀ (a : Nat) (c : Prop) (f : ¬ (4 = a) → Nat) (g : Nat), ¬ (c ∨ a < 5) → (if h : ¬ (4 = a) then f h else g) = g ===>
  ∀ (a : Nat) (c : Prop) (f : ¬ (4 = a) → Nat) (g : Nat) (h : ¬ (c ∨ a < 5)),
    g = f (@Blaster.nat_not_eq_of_lt_left 4 a
            (@Blaster.nat_sub_one_lt_of_not_lt a 5
              (@of_decide_eq_true (¬ ((0 : Nat) = 5))
              (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))
              (@rfl Bool (@decide (¬ ((0 : Nat) = 5)) (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5)))))
              (@And.right (¬ c) (¬ (a < 5)) (@Blaster.and_not_from_not_or c (a < 5) h))))

-- 5 = a → (if h : a < 6 then f h else g) = g ===> g = f (nat_lt_add_one_of_not_lt 5 a (nat_not_lt_left_of_eq 5 a h))
#testOptimize [ "DerivedProofEqNat_4" ] (norm-result: 1)
  ∀ (a : Nat) (f : a < 6 → Nat) (g : Nat), 5 = a → (if h : a < 6 then f h else g) = g ===>
  ∀ (a : Nat) (f : a < 6 → Nat) (g : Nat) (h : 5 = a),
    g = f (@Blaster.nat_lt_add_one_of_not_lt 5 a (@Blaster.nat_not_lt_left_of_eq 5 a h))

-- 5 = a → (if h : 4 < a then f h else g) = g ===> g = f (nat_sub_one_lt_of_not_lt a 5 (of_decide_eq_true ..) (nat_not_lt_right_of_eq 5 a h))
#testOptimize [ "DerivedProofEqNat_5" ] (norm-result: 1)
  ∀ (a : Nat) (f : 4 < a → Nat) (g : Nat), 5 = a → (if h : 4 < a then f h else g) = g ===>
  ∀ (a : Nat) (f : 4 < a → Nat) (g : Nat) (h : 5 = a),
    g = f (@Blaster.nat_sub_one_lt_of_not_lt a 5
            (@of_decide_eq_true (¬ ((0 : Nat) = 5))
              (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5))
              (@rfl Bool (@decide (¬ ((0 : Nat) = 5)) (@instDecidableNot ((0 : Nat) = 5) (instDecidableEqNat 0 5)))))
            (@Blaster.nat_not_lt_right_of_eq 5 a h))

/-! Int relational / equality facts. -/

-- a < b → (if h : ¬ (b < a) then f h else g) = g ===> g = f (int_not_lt_of_lt a b h)
#testOptimize [ "DerivedProofRelInt_1" ]
  ∀ (a b : Int) (f : ¬ (b < a) → Int) (g : Int), a < b → (if h : ¬ (b < a) then f h else g) = g ===>
  ∀ (a b : Int) (f : ¬ (b < a) → Int) (g : Int) (h : a < b), g = f (@Blaster.int_not_lt_of_lt a b h)

-- a < b → (if h : ¬ (a = b) then f h else g) = g ===> g = f (int_not_eq_of_lt_left a b h)
#testOptimize [ "DerivedProofRelInt_2" ]
  ∀ (a b : Int) (f : ¬ (a = b) → Int) (g : Int), a < b → (if h : ¬ (a = b) then f h else g) = g ===>
  ∀ (a b : Int) (f : ¬ (a = b) → Int) (g : Int) (h : a < b), g = f (@Blaster.int_not_eq_of_lt_left a b h)

-- b < a → (if h : ¬ (a = b) then f h else g) = g ===> g = f (int_not_eq_of_lt_left_sym b a h)
#testOptimize [ "DerivedProofRelInt_3" ]
  ∀ (a b : Int) (f : ¬ (a = b) → Int) (g : Int), b < a → (if h : ¬ (a = b) then f h else g) = g ===>
  ∀ (a b : Int) (f : ¬ (a = b) → Int) (g : Int) (h : b < a), g = f (@Blaster.int_not_eq_of_lt_left_sym b a h)

-- 5 < a → (if h : 0 < a then f h else g) = g ===> g = f (Int.lt_trans (of_decide_eq_true ..) h)
#testOptimize [ "DerivedProofRelInt_4" ] (norm-result: 1)
  ∀ (a : Int) (f : 0 < a → Int) (g : Int), 5 < a → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Int) (f : 0 < a → Int) (g : Int) (h : 5 < a),
    g = f (@Int.lt_trans 0 5 a
            (@of_decide_eq_true ((0 : Int) < 5) (Int.decLt 0 5)
              (@rfl Bool (@decide ((0 : Int) < 5) (Int.decLt 0 5))))
            h)

-- 5 < a → (if h : ¬ (0 = a) then f h else g) = g ===> g = f (int_not_zero_eq_of_lt_zero_lt 5 a h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofRelInt_5" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int), 5 < a → (if h : ¬ (0 = a) then f h else g) = g ===>
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int) (h : 5 < a),
    g = f (@Blaster.int_not_zero_eq_of_lt_zero_lt 5 a h
            (@of_decide_eq_true ((0 : Int) < 5) (Int.decLt 0 5)
              (@rfl Bool (@decide ((0 : Int) < 5) (Int.decLt 0 5)))))

-- a < -5 → (if h : a < 0 then f h else g) = g ===> g = f (Int.lt_trans h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofRelInt_6" ] (norm-result: 1)
  ∀ (a : Int) (f : a < 0 → Int) (g : Int), a < -5 → (if h : a < 0 then f h else g) = g ===>
  ∀ (a : Int) (f : a < 0 → Int) (g : Int) (h : a < Int.negSucc 4),
    g = f (@Int.lt_trans a (Int.negSucc 4) 0 h
            (@of_decide_eq_true (Int.negSucc 4 < (0 : Int)) (Int.decLt (Int.negSucc 4) 0)
              (@rfl Bool (@decide (Int.negSucc 4 < (0 : Int)) (Int.decLt (Int.negSucc 4) 0)))))

-- a < -5 → (if h : ¬ (0 = a) then f h else g) = g ===> g = f (int_not_zero_eq_of_lt_lt_zero a (-5) h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofRelInt_7" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int), a < -5 → (if h : ¬ (0 = a) then f h else g) = g ===>
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int) (h : a < Int.negSucc 4),
    g = f (@Blaster.int_not_zero_eq_of_lt_lt_zero a (Int.negSucc 4) h
            (@of_decide_eq_true (Int.negSucc 4 < (0 : Int)) (Int.decLt (Int.negSucc 4) 0)
              (@rfl Bool (@decide (Int.negSucc 4 < (0 : Int)) (Int.decLt (Int.negSucc 4) 0)))))

-- 5 < a → (if h : ¬ (a < 0) then f h else g) = g ===>
-- g = f (int_sub_one_lt_of_not_lt a 0 (int_not_lt_of_lt 0 a (Int.lt_trans 0 5 a (of_decide_eq_true ..) h)))
#testOptimize [ "DerivedProofRelInt_8" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (a < 0) → Int) (g : Int), 5 < a → (if h : ¬ (a < 0) then f h else g) = g ===>
  ∀ (a : Int) (f : Int.negSucc 0 < a → Int) (g : Int) (h : 5 < a),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a 0
          (@Blaster.int_not_lt_of_lt 0 a
            (@Int.lt_trans 0 5 a
              (@of_decide_eq_true (0 < 5) (Int.decLt 0 5)
                (@rfl Bool (@decide (0 < 5) (Int.decLt 0 5))))
              h)))

-- 5 < a → (if h : 0 ≤ a then f h else g) = g ===>
-- g = f (int_sub_one_lt_of_not_lt a 0 (int_not_lt_of_lt 0 a (Int.lt_trans 0 5 a (of_decide_eq_true ..) h)))
#testOptimize [ "DerivedProofRelInt_9" ] (norm-result: 1)
  ∀ (a : Int) (f : 0 ≤ a → Int) (g : Int), 5 < a → (if h : 0 ≤ a then f h else g) = g ===>
  ∀ (a : Int) (f : Int.negSucc 0 < a → Int) (g : Int) (h : 5 < a),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a 0
          (@Blaster.int_not_lt_of_lt 0 a
            (@Int.lt_trans 0 5 a
              (@of_decide_eq_true (0 < 5) (Int.decLt 0 5)
                (@rfl Bool (@decide (0 < 5) (Int.decLt 0 5))))
              h)))

-- a < -5 → (if h : ¬ (0 < a) then f h else g) = g ===>
-- g = f (int_lt_add_one_of_not_lt 0 a (int_not_lt_of_lt a 0 (lt_trans a (-5) 0 h (of_decide_eq_true ..))))
#testOptimize [ "DerivedProofRelInt_10" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (0 < a) → Int) (g : Int), a < -5 → (if h : ¬ (0 < a) then f h else g) = g ===>
  ∀ (a : Int) (f : a < 1 → Int) (g : Int) (h : a < Int.negSucc 4),
    g = f (@Blaster.int_lt_add_one_of_not_lt 0 a
            (@Blaster.int_not_lt_of_lt a 0
              (@Int.lt_trans a (Int.negSucc 4) 0 h
                (@of_decide_eq_true (Int.negSucc 4 < 0) (Int.decLt (Int.negSucc 4) 0)
                  (@rfl Bool (@decide (Int.negSucc 4 < 0) (Int.decLt (Int.negSucc 4) 0)))))))

-- a < -5 → (if h : a ≤ 0 then f h else g) = g ===>
-- g = f (int_lt_add_one_of_not_lt 0 a (int_not_lt_of_lt a 0 (lt_trans a (-5) 0 h (of_decide_eq_true ..))))
#testOptimize [ "DerivedProofRelInt_11" ] (norm-result: 1)
  ∀ (a : Int) (f : a ≤ 0 → Int) (g : Int), a < -5 → (if h : a ≤ 0 then f h else g) = g ===>
  ∀ (a : Int) (f : a < 1 → Int) (g : Int) (h : a < Int.negSucc 4),
    g = f (@Blaster.int_lt_add_one_of_not_lt 0 a
            (@Blaster.int_not_lt_of_lt a 0
              (@Int.lt_trans a (Int.negSucc 4) 0 h
                (@of_decide_eq_true (Int.negSucc 4 < 0) (Int.decLt (Int.negSucc 4) 0)
                  (@rfl Bool (@decide (Int.negSucc 4 < 0) (Int.decLt (Int.negSucc 4) 0)))))))

-- a = b → (if h : ¬ (a < b) then f h else g) = g ===> g = f (int_not_lt_left_of_eq a b h)
#testOptimize [ "DerivedProofEqInt_1" ]
  ∀ (a b : Int) (f : ¬ (a < b) → Int) (g : Int), a = b → (if h : ¬ (a < b) then f h else g) = g ===>
  ∀ (a b : Int) (f : ¬ (a < b) → Int) (g : Int) (h : a = b), g = f (@Blaster.int_not_lt_left_of_eq a b h)

-- a = b → (if h : ¬ (b < a) then f h else g) = g ===> g = f (int_not_lt_right_of_eq a b h)
#testOptimize [ "DerivedProofEqInt_2" ]
  ∀ (a b : Int) (f : ¬ (b < a) → Int) (g : Int), a = b → (if h : ¬ (b < a) then f h else g) = g ===>
  ∀ (a b : Int) (f : ¬ (b < a) → Int) (g : Int) (h : a = b), g = f (@Blaster.int_not_lt_right_of_eq a b h)

-- 5 = a → (if h : ¬ (0 = a) then f h else g) = g ===> g = f (int_not_zero_eq_of_eq_neq 5 a h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofEqInt_3" ] (norm-result: 1)
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int), 5 = a → (if h : ¬ (0 = a) then f h else g) = g ===>
  ∀ (a : Int) (f : ¬ (0 = a) → Int) (g : Int) (h : 5 = a),
    g = f (@Blaster.int_not_zero_eq_of_eq_neq 5 a h
            (@of_decide_eq_true (¬ ((0 : Int) = 5))
              (@instDecidableNot ((0 : Int) = 5) (Int.instDecidableEq 0 5))
              (@rfl Bool (@decide (¬ ((0 : Int) = 5)) (@instDecidableNot ((0 : Int) = 5) (Int.instDecidableEq 0 5))))))

-- 5 = a → (if h : 0 < a then f h else g) = g ===> g = f (int_zero_lt_of_eq_zero_lt 5 a h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofEqInt_4" ] (norm-result: 1)
  ∀ (a : Int) (f : 0 < a → Int) (g : Int), 5 = a → (if h : 0 < a then f h else g) = g ===>
  ∀ (a : Int) (f : 0 < a → Int) (g : Int) (h : 5 = a),
    g = f (@Blaster.int_zero_lt_of_eq_zero_lt 5 a h
            (@of_decide_eq_true ((0 : Int) < 5) (Int.decLt 0 5)
              (@rfl Bool (@decide ((0 : Int) < 5) (Int.decLt 0 5)))))

-- -5 = a → (if h : a < 0 then f h else g) = g ===> g = f (int_lt_zero_of_eq_lt_zero (-5) a h (of_decide_eq_true ..))
#testOptimize [ "DerivedProofEqInt_5" ] (norm-result: 1)
  ∀ (a : Int) (f : a < 0 → Int) (g : Int), -5 = a → (if h : a < 0 then f h else g) = g ===>
  ∀ (a : Int) (f : a < 0 → Int) (g : Int) (h : Int.negSucc 4 = a),
    g = f (@Blaster.int_lt_zero_of_eq_lt_zero (Int.negSucc 4) a h
            (@of_decide_eq_true (Int.negSucc 4 < (0 : Int)) (Int.decLt (Int.negSucc 4) 0)
              (@rfl Bool (@decide (Int.negSucc 4 < (0 : Int)) (Int.decLt (Int.negSucc 4) 0)))))

-- 5 < a → (if h : 4 < a then f h else g) = g ===> g = f (int_sub_one_lt_of_not_lt a 5 (int_not_lt_of_lt 5 a h))
#testOptimize [ "DerivedProofRelInt_12" ] (norm-result: 1)
  ∀ (a : Int) (f : 4 < a → Int) (g : Int), 5 < a → (if h : 4 < a then f h else g) = g ===>
  ∀ (a : Int) (f : 4 < a → Int) (g : Int) (h : 5 < a),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a 5 (@Blaster.int_not_lt_of_lt 5 a h))

-- -5 < a → (if h : -6 < a then f h else g) = g ===> g = f (int_sub_one_lt_of_not_lt a (-5) (int_not_lt_of_lt (-5) a h))
#testOptimize [ "DerivedProofRelInt_13" ] (norm-result: 1)
  ∀ (a : Int) (f : -6 < a → Int) (g : Int), -5 < a → (if h : -6 < a then f h else g) = g ===>
  ∀ (a : Int) (f : Int.negSucc 5 < a → Int) (g : Int) (h : Int.negSucc 4 < a),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a (Int.negSucc 4) (@Blaster.int_not_lt_of_lt (Int.negSucc 4) a h))

-- a < 5 → (if h : a < 6 then f h else g) = g ===> g = f (int_lt_add_one_of_not_lt 5 a (int_not_lt_of_lt a 5 h))
#testOptimize [ "DerivedProofRelInt_14" ] (norm-result: 1)
  ∀ (a : Int) (f : a < 6 → Int) (g : Int), a < 5 → (if h : a < 6 then f h else g) = g ===>
  ∀ (a : Int) (f : a < 6 → Int) (g : Int) (h : a < 5),
    g = f (@Blaster.int_lt_add_one_of_not_lt 5 a (@Blaster.int_not_lt_of_lt a 5 h))

-- a < -5 → (if h : a < -4 then f h else g) = g ===> g = f (int_lt_add_one_of_not_lt (-5) a (int_not_lt_of_lt a (-5) h))
#testOptimize [ "DerivedProofRelInt_15" ] (norm-result: 1)
  ∀ (a : Int) (f : a < -4 → Int) (g : Int), a < -5 → (if h : a < -4 then f h else g) = g ===>
  ∀ (a : Int) (f : a < Int.negSucc 3 → Int) (g : Int) (h : a < Int.negSucc 4),
    g = f (@Blaster.int_lt_add_one_of_not_lt (Int.negSucc 4) a (@Blaster.int_not_lt_of_lt a (Int.negSucc 4) h))

-- ¬ (c ∨ a < 5) → (if h : 4 < a then f h else g) = g ===> g = f (int_sub_one_lt_of_not_lt a 5 (And.right _ _ (and_not_from_not_or c (a < 5) h)))
#testOptimize [ "DerivedProofRelInt_16" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop) (f : 4 < a → Int) (g : Int), ¬ (c ∨ a < 5) → (if h : 4 < a then f h else g) = g ===>
  ∀ (a : Int) (c : Prop) (f : 4 < a → Int) (g : Int) (h : ¬ (c ∨ a < 5)),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a 5
            (@And.right (¬ c) (¬ (a < 5)) (@Blaster.and_not_from_not_or c (a < 5) h)))

-- ¬ (c ∨ -5 < a) → (if h : a < -4 then f h else g) = g ===>
-- g = f (int_lt_add_one_of_not_lt (-5) a (And.right _ _ (and_not_from_not_or c (-5 < a) h)))
#testOptimize [ "DerivedProofRelInt_17" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop) (f : a < -4 → Int) (g : Int), ¬ (c ∨ -5 < a) → (if h : a < -4 then f h else g) = g ===>
  ∀ (a : Int) (c : Prop) (f : a < Int.negSucc 3 → Int) (g : Int) (h : ¬ (c ∨ Int.negSucc 4 < a)),
    g = f (@Blaster.int_lt_add_one_of_not_lt (Int.negSucc 4) a
            (@And.right (¬ c) (¬ (Int.negSucc 4 < a)) (@Blaster.and_not_from_not_or c (Int.negSucc 4 < a) h)))

-- ¬ (c ∨ a < 5) → (if h : ¬ (4 = a) then f h else g) = g ===>
-- g = f (int_not_eq_of_lt_left 4 a (int_sub_one_lt_of_not_lt a 5 (And.right _ _ (and_not_from_not_or c (a < 5) h))))
#testOptimize [ "DerivedProofRelInt_18" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop) (f : ¬ (4 = a) → Int) (g : Int), ¬ (c ∨ a < 5) → (if h : ¬ (4 = a) then f h else g) = g ===>
  ∀ (a : Int) (c : Prop) (f : ¬ (4 = a) → Int) (g : Int) (h : ¬ (c ∨ a < 5)),
    g = f (@Blaster.int_not_eq_of_lt_left 4 a
            (@Blaster.int_sub_one_lt_of_not_lt a 5
              (@And.right (¬ c) (¬ (a < 5)) (@Blaster.and_not_from_not_or c (a < 5) h))))

-- ¬ (c ∨ -5 < a) → (if h : ¬ (-4 = a) then f h else g) = g ===>
-- g = f (int_not_eq_of_lt_left_sym a (-4) (int_lt_add_one_of_not_lt (-5) a (And.right _ _ (and_not_from_not_or c (-5 < a) h))))
#testOptimize [ "DerivedProofRelInt_19" ] (norm-result: 1)
  ∀ (a : Int) (c : Prop) (f : ¬ (-4 = a) → Int) (g : Int), ¬ (c ∨ -5 < a) → (if h : ¬ (-4 = a) then f h else g) = g ===>
  ∀ (a : Int) (c : Prop) (f : ¬ (Int.negSucc 3 = a) → Int) (g : Int) (h : ¬ (c ∨ Int.negSucc 4 < a)),
    g = f (@Blaster.int_not_eq_of_lt_left_sym a (Int.negSucc 3)
            (@Blaster.int_lt_add_one_of_not_lt (Int.negSucc 4) a
              (@And.right (¬ c) (¬ (Int.negSucc 4 < a)) (@Blaster.and_not_from_not_or c (Int.negSucc 4 < a) h))))

-- 5 = a → (if h : a < 6 then f h else g) = g ===> g = f (int_lt_add_one_of_not_lt 5 a (int_not_lt_left_of_eq 5 a h))
#testOptimize [ "DerivedProofEqInt_6" ] (norm-result: 1)
  ∀ (a : Int) (f : a < 6 → Int) (g : Int), 5 = a → (if h : a < 6 then f h else g) = g ===>
  ∀ (a : Int) (f : a < 6 → Int) (g : Int) (h : 5 = a),
    g = f (@Blaster.int_lt_add_one_of_not_lt 5 a (@Blaster.int_not_lt_left_of_eq 5 a h))

-- 5 = a → (if h : 4 < a then f h else g) = g ===> g = f (int_sub_one_lt_of_not_lt a 5 (int_not_lt_right_of_eq 5 a h))
#testOptimize [ "DerivedProofEqInt_7" ] (norm-result: 1)
  ∀ (a : Int) (f : 4 < a → Int) (g : Int), 5 = a → (if h : 4 < a then f h else g) = g ===>
  ∀ (a : Int) (f : 4 < a → Int) (g : Int) (h : 5 = a),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a 5 (@Blaster.int_not_lt_right_of_eq 5 a h))

-- 0 = a → (if h : -1 < a then f h else g) = g ===> g = f (int_sub_one_lt_of_not_lt a 0 (int_not_lt_right_of_eq 0 a h))
#testOptimize [ "DerivedProofEqInt_8" ] (norm-result: 1)
  ∀ (a : Int) (f : -1 < a → Int) (g : Int), 0 = a → (if h : -1 < a then f h else g) = g ===>
  ∀ (a : Int) (f : Int.negSucc 0 < a → Int) (g : Int) (h : 0 = a),
    g = f (@Blaster.int_sub_one_lt_of_not_lt a 0 (@Blaster.int_not_lt_right_of_eq 0 a h))

-- 0 = a → (if h : a < 1 then f h else g) = g ===> g = f (int_lt_add_one_of_not_lt 0 a (int_not_lt_left_of_eq 0 a h))
#testOptimize [ "DerivedProofEqInt_9" ] (norm-result: 1)
  ∀ (a : Int) (f : a < 1 → Int) (g : Int), 0 = a → (if h : a < 1 then f h else g) = g ===>
  ∀ (a : Int) (f : a < 1 → Int) (g : Int) (h : 0 = a),
    g = f (@Blaster.int_lt_add_one_of_not_lt 0 a (@Blaster.int_not_lt_left_of_eq 0 a h))

/-! Dependent if-then-else facts. -/

axiom kd : (a b c : Prop) → (c → a) → Nat
axiom kd' : (a b c : Prop) → (¬ c → b) → Nat
axiom kd'' : (a b : Prop) → (x : Bool) → (false = x → b) → Nat

-- (if c then a else b) → kd a b c h = 0 ===> 0 = kd a b c (And.left (c → a) (¬ c → b) (and_implies_from_dite c _ _ h))
#testOptimize [ "DerivedProofDite_1" ] (norm-result: 1)
  ∀ (a b c : Prop) [Decidable c] (h : c → a), (if c then a else b) → kd a b c h = 0 ===>
  ∀ (a b c : Prop), (c → a) → ∀ (h : Blaster.dite' c (fun _ => a) (fun _ => b)),
    0 = kd a b c (@And.left (c → a) (¬ c → b) (@Blaster.and_implies_from_dite c (fun _ => a) (fun _ => b) h))

-- (if c then a else b) → kd' a b c h = 0 ===> 0 = kd' a b c (And.right (c → a) (¬ c → b) (and_implies_from_dite c _ _ h))
#testOptimize [ "DerivedProofDite_2" ] (norm-result: 1)
  ∀ (a b c : Prop) [Decidable c] (h : ¬ c → b), (if c then a else b) → kd' a b c h = 0 ===>
  ∀ (a b c : Prop), (¬ c → b) → ∀ (h : Blaster.dite' c (fun _ => a) (fun _ => b)),
    0 = kd' a b c (@And.right (c → a) (¬ c → b) (@Blaster.and_implies_from_dite c (fun _ => a) (fun _ => b) h))

-- (if x then a else b) → kd'' a b x h = 0 ===>
--   0 = kd'' a b x (false_eq_imp_of_not_true_imp x b (And.right _ _ (and_implies_from_dite (true = x) _ _ h)))
#testOptimize [ "DerivedProofDite_3" ] (norm-result: 1)
  ∀ (a b : Prop) (x : Bool) (h : false = x → b), (if x then a else b) → kd'' a b x h = 0 ===>
  ∀ (a b : Prop) (x : Bool), (false = x → b) → ∀ (h : Blaster.dite' (true = x) (fun _ => a) (fun _ => b)),
    0 = kd'' a b x
          (@Blaster.false_eq_imp_of_not_true_imp x b
            (@And.right (true = x → a) (¬ (true = x) → b)
              (@Blaster.and_implies_from_dite (true = x) (fun _ => a) (fun _ => b) h)))


/-! Negated conjunction facts from a disjunction (`addNotOrFacts`). -/

-- (¬ p ∨ ¬ q) → (if h : p ∧ q then g else f h) = g ===> g = f (not_and_from_or_not_not h)
#testOptimize [ "DerivedProofOrNotAnd_1" ]
  ∀ (p q : Prop) [Decidable p] [Decidable q] (f : ¬ (p ∧ q) → Nat) (g : Nat),
    (¬ p ∨ ¬ q) → (if h : p ∧ q then g else f h) = g ===>
  ∀ (p q : Prop) (f : ¬ (p ∧ q) → Nat) (g : Nat) (h : ¬ p ∨ ¬ q), g = f (@Blaster.not_and_from_or_not_not p q h)

-- (¬ p ∨ ¬ q) → (if h : q ∧ p then g else f h) = g ===> g = f (not_and_from_or_not_not h)
#testOptimize [ "DerivedProofOrNotAnd_2" ]
  ∀ (p q : Prop) [Decidable p] [Decidable q] (f : ¬ (q ∧ p) → Nat) (g : Nat),
    (¬ p ∨ ¬ q) → (if h : q ∧ p then g else f h) = g ===>
  ∀ (p q : Prop) (f : ¬ (p ∧ q) → Nat) (g : Nat) (h : ¬ p ∨ ¬ q), g = f (@Blaster.not_and_from_or_not_not p q h)

-- (¬ fp x ∨ ¬ gp y) → (if h : fp x ∧ gp y then g else f h) = g ===> g = f (not_and_from_or_not_not h)
#testOptimize [ "DerivedProofOrNotAnd_3" ]
  ∀ (x y : Nat) [Decidable (fp x)] [Decidable (gp y)] (f : ¬ (fp x ∧ gp y) → Nat) (g : Nat),
    (¬ fp x ∨ ¬ gp y) → (if h : fp x ∧ gp y then g else f h) = g ===>
  ∀ (x y : Nat) (f : ¬ (fp x ∧ gp y) → Nat) (g : Nat) (h : ¬ fp x ∨ ¬ gp y),
    g = f (@Blaster.not_and_from_or_not_not (fp x) (gp y) h)

-- ((¬ p ∨ ¬ q) ∧ r) → (if h : p ∧ q then g else f h) = g ===> g = f (not_and_from_or_not_not (And.right h))
#testOptimize [ "DerivedProofOrNotAnd_4" ]
  ∀ (p q r : Prop) [Decidable p] [Decidable q] (f : ¬ (p ∧ q) → Nat) (g : Nat),
    ((¬ p ∨ ¬ q) ∧ r) → (if h : p ∧ q then g else f h) = g ===>
  ∀ (p q r : Prop) (f : ¬ (p ∧ q) → Nat) (g : Nat) (h : r ∧ (¬ p ∨ ¬ q)),
    g = f (@Blaster.not_and_from_or_not_not p q (@And.right r (¬ p ∨ ¬ q) h))

-- (p ∨ ¬ q) → (if h : q ∧ ¬ p then g else f h) = g ===> g = f (not_and_from_or_not_right h)
#testOptimize [ "DerivedProofOrNotAnd_5" ]
  ∀ (p q : Prop) [Decidable p] [Decidable q] (f : ¬ (q ∧ ¬ p) → Nat) (g : Nat),
    (p ∨ ¬ q) → (if h : q ∧ ¬ p then g else f h) = g ===>
  ∀ (p q : Prop) (f : ¬ (q ∧ ¬ p) → Nat) (g : Nat) (h : p ∨ ¬ q), g = f (@Blaster.not_and_from_or_not_right_comm p q h)

-- (p ∨ ¬ fp x) → (if h : ¬ p ∧ fp x then g else f h) = g ===> g = f (not_and_from_or_not_right h)
#testOptimize [ "DerivedProofOrNotAnd_6" ]
  ∀ (x : Nat) (p : Prop) [Decidable p] [Decidable (fp x)] (f : ¬ (¬ p ∧ fp x) → Nat) (g : Nat),
    (p ∨ ¬ fp x) → (if h : ¬ p ∧ fp x then g else f h) = g ===>
  ∀ (x : Nat) (p : Prop) (f : ¬ (¬ p ∧ fp x) → Nat) (g : Nat) (h : p ∨ ¬ fp x),
    g = f (@Blaster.not_and_from_or_not_right p (fp x) h)

-- (¬ c ∨ fp x) → (if h : c ∧ ¬ fp x then g else f h) = g ===> g = f (not_and_from_or_not_left h)
#testOptimize [ "DerivedProofOrNotAnd_7" ]
  ∀ (x : Nat) (c : Prop) [Decidable c] [Decidable (fp x)] (f : ¬ (c ∧ ¬ fp x) → Nat) (g : Nat),
    (¬ c ∨ fp x) → (if h : c ∧ ¬ fp x then g else f h) = g ===>
  ∀ (x : Nat) (c : Prop) (f : ¬ (c ∧ ¬ fp x) → Nat) (g : Nat) (h : ¬ c ∨ fp x),
    g = f (@Blaster.not_and_from_or_not_left c (fp x) h)

-- (¬ gp y ∨ fp x) → (if h : ¬ fp x ∧ gp y then g else f h) = g ===> g = f (not_and_from_or_not_left_comm h)
#testOptimize [ "DerivedProofOrNotAnd_8" ]
  ∀ (x y : Nat) [Decidable (fp x)] [Decidable (gp y)] (f : ¬ (¬ fp x ∧ gp y) → Nat) (g : Nat),
    (¬ gp y ∨ fp x) → (if h : ¬ fp x ∧ gp y then g else f h) = g ===>
  ∀ (x y : Nat) (f : ¬ (¬ fp x ∧ gp y) → Nat) (g : Nat) (h : ¬ gp y ∨ fp x),
    g = f (@Blaster.not_and_from_or_not_left_comm (gp y) (fp x) h)

-- (r ∧ (s ∧ (¬ p ∨ ¬ q))) → (if h : p ∧ q then g else f h) = g ===> g = f (not_and_from_or_not_not (And.right (And.right h)))
#testOptimize [ "DerivedProofOrNotAnd_9" ]
  ∀ (p q r s : Prop) [Decidable p] [Decidable q] (f : ¬ (p ∧ q) → Nat) (g : Nat),
    (r ∧ (s ∧ (¬ p ∨ ¬ q))) → (if h : p ∧ q then g else f h) = g ===>
  ∀ (p q r s : Prop) (f : ¬ (p ∧ q) → Nat) (g : Nat) (h : r ∧ (s ∧ (¬ p ∨ ¬ q))),
    g = f (@Blaster.not_and_from_or_not_not p q (@And.right s (¬ p ∨ ¬ q) (@And.right r (s ∧ (¬ p ∨ ¬ q)) h)))

/-! The declared (non-normalized) type of a parameter is looked up in the hypothesis map: the
    derived fact provides the proof (`kna`), even when the declared type normalizes to the hypothesis
    itself (`¬ (¬ p ∧ ¬ q)` is normalized to `p ∨ q`). -/

axiom kna : (a b : Prop) → ¬ (a ∧ b) → Nat
axiom kno : (a b : Prop) → ¬ (a ∨ b) → Nat

-- (¬ p ∨ ¬ q) → kna p q h = 0 ===> 0 = kna p q (not_and_from_or_not_not h)
#testOptimize [ "DerivedProofOrNotAnd_10" ] (norm-result: 1)
  ∀ (p q : Prop) (h : ¬ (p ∧ q)), (¬ p ∨ ¬ q) → kna p q h = 0 ===>
  ∀ (p q : Prop), ¬ (p ∧ q) → ∀ (h : ¬ p ∨ ¬ q), 0 = kna p q (@Blaster.not_and_from_or_not_not p q h)

-- (p ∨ ¬ q) → kna q (¬ p) h = 0 ===> 0 = kna q (¬ p) (not_and_from_or_not_right h)
#testOptimize [ "DerivedProofOrNotAnd_11" ] (norm-result: 1)
  ∀ (p q : Prop) (h : ¬ (q ∧ ¬ p)), (p ∨ ¬ q) → kna q (¬ p) h = 0 ===>
  ∀ (p q : Prop), ¬ (q ∧ ¬ p) → ∀ (h : p ∨ ¬ q), 0 = kna q (¬ p) (@Blaster.not_and_from_or_not_right_comm p q h)

-- (fp x ∨ ¬ c) → kna c (¬ fp x) h = 0 ===> 0 = kna c (¬ fp x) (not_and_from_or_not_left h)
#testOptimize [ "DerivedProofOrNotAnd_12" ] (norm-result: 1)
  ∀ (x : Nat) (c : Prop) (h : ¬ (c ∧ ¬ fp x)), (fp x ∨ ¬ c) → kna c (¬ fp x) h = 0 ===>
  ∀ (x : Nat) (c : Prop), ¬ (c ∧ ¬ fp x) → ∀ (h : ¬ c ∨ fp x), 0 = kna c (¬ fp x) (@Blaster.not_and_from_or_not_left c (fp x) h)

-- (p ∨ q) → kna (¬ p) (¬ q) h = 0 ===> 0 = kna (¬ p) (¬ q) (not_and_from_or h)
#testOptimize [ "DerivedProofOrNotAnd_13" ] (norm-result: 1)
  ∀ (p q : Prop) (h : ¬ (¬ p ∧ ¬ q)), (p ∨ q) → kna (¬ p) (¬ q) h = 0 ===>
  ∀ (p q : Prop) (h : p ∨ q), 0 = kna (¬ p) (¬ q) (@Blaster.not_and_from_or p q h)

-- (fp x ∨ gp y) → kna (¬ fp x) (¬ gp y) h = 0 ===> 0 = kna (¬ fp x) (¬ gp y) (not_and_from_or h)
#testOptimize [ "DerivedProofOrNotAnd_14" ] (norm-result: 1)
  ∀ (x y : Nat) (h : ¬ (¬ fp x ∧ ¬ gp y)), (fp x ∨ gp y) → kna (¬ fp x) (¬ gp y) h = 0 ===>
  ∀ (x y : Nat) (h : fp x ∨ gp y), 0 = kna (¬ fp x) (¬ gp y) (@Blaster.not_and_from_or (fp x) (gp y) h)

/-! Negated disjunction facts from a conjunction (`addNotAndFacts`). -/

-- (¬ p ∧ ¬ q) → (if h : p ∨ q then g else f h) = g ===> g = f (not_or_from_and_not_not h)
#testOptimize [ "DerivedProofAndNotOr_1" ]
  ∀ (p q : Prop) [Decidable p] [Decidable q] (f : ¬ (p ∨ q) → Nat) (g : Nat),
    (¬ p ∧ ¬ q) → (if h : p ∨ q then g else f h) = g ===>
  ∀ (p q : Prop) (f : ¬ (p ∨ q) → Nat) (g : Nat) (h : ¬ p ∧ ¬ q), g = f (@Blaster.not_or_from_and_not_not p q h)

-- (¬ p ∧ ¬ q) → (if h : q ∨ p then g else f h) = g ===> g = f (not_or_from_and_not_not h)
#testOptimize [ "DerivedProofAndNotOr_2" ]
  ∀ (p q : Prop) [Decidable p] [Decidable q] (f : ¬ (q ∨ p) → Nat) (g : Nat),
    (¬ p ∧ ¬ q) → (if h : q ∨ p then g else f h) = g ===>
  ∀ (p q : Prop) (f : ¬ (p ∨ q) → Nat) (g : Nat) (h : ¬ p ∧ ¬ q), g = f (@Blaster.not_or_from_and_not_not p q h)

-- (¬ fp x ∧ ¬ gp y) → (if h : fp x ∨ gp y then g else f h) = g ===> g = f (not_or_from_and_not_not h)
#testOptimize [ "DerivedProofAndNotOr_3" ]
  ∀ (x y : Nat) [Decidable (fp x)] [Decidable (gp y)] (f : ¬ (fp x ∨ gp y) → Nat) (g : Nat),
    (¬ fp x ∧ ¬ gp y) → (if h : fp x ∨ gp y then g else f h) = g ===>
  ∀ (x y : Nat) (f : ¬ (fp x ∨ gp y) → Nat) (g : Nat) (h : ¬ fp x ∧ ¬ gp y),
    g = f (@Blaster.not_or_from_and_not_not (fp x) (gp y) h)

-- (p ∧ ¬ q) → (if h : q ∨ ¬ p then g else f h) = g ===> g = f (not_or_from_and_not_right h)
#testOptimize [ "DerivedProofAndNotOr_4" ]
  ∀ (p q : Prop) [Decidable p] [Decidable q] (f : ¬ (q ∨ ¬ p) → Nat) (g : Nat),
    (p ∧ ¬ q) → (if h : q ∨ ¬ p then g else f h) = g ===>
  ∀ (p q : Prop) (f : ¬ (q ∨ ¬ p) → Nat) (g : Nat) (h : p ∧ ¬ q), g = f (@Blaster.not_or_from_and_not_right_comm p q h)

-- (p ∧ ¬ fp x) → (if h : ¬ p ∨ fp x then g else f h) = g ===> g = f (not_or_from_and_not_right h)
#testOptimize [ "DerivedProofAndNotOr_5" ]
  ∀ (x : Nat) (p : Prop) [Decidable p] [Decidable (fp x)] (f : ¬ (¬ p ∨ fp x) → Nat) (g : Nat),
    (p ∧ ¬ fp x) → (if h : ¬ p ∨ fp x then g else f h) = g ===>
  ∀ (x : Nat) (p : Prop) (f : ¬ (¬ p ∨ fp x) → Nat) (g : Nat) (h : p ∧ ¬ fp x),
    g = f (@Blaster.not_or_from_and_not_right p (fp x) h)

-- (fp x ∧ ¬ c) → (if h : c ∨ ¬ fp x then g else f h) = g ===> g = f (not_or_from_and_not_left h)
#testOptimize [ "DerivedProofAndNotOr_6" ]
  ∀ (x : Nat) (c : Prop) [Decidable c] [Decidable (fp x)] (f : ¬ (c ∨ ¬ fp x) → Nat) (g : Nat),
    (fp x ∧ ¬ c) → (if h : c ∨ ¬ fp x then g else f h) = g ===>
  ∀ (x : Nat) (c : Prop) (f : ¬ (c ∨ ¬ fp x) → Nat) (g : Nat) (h : ¬ c ∧ fp x),
    g = f (@Blaster.not_or_from_and_not_left c (fp x) h)

-- (¬ gp y ∧ fp x) → (if h : ¬ fp x ∨ gp y then g else f h) = g ===> g = f (not_or_from_and_not_left_comm h)
#testOptimize [ "DerivedProofAndNotOr_7" ]
  ∀ (x y : Nat) [Decidable (fp x)] [Decidable (gp y)] (f : ¬ (¬ fp x ∨ gp y) → Nat) (g : Nat),
    (¬ gp y ∧ fp x) → (if h : ¬ fp x ∨ gp y then g else f h) = g ===>
  ∀ (x y : Nat) (f : ¬ (¬ fp x ∨ gp y) → Nat) (g : Nat) (h : ¬ gp y ∧ fp x),
    g = f (@Blaster.not_or_from_and_not_left_comm (gp y) (fp x) h)

-- (p ∧ q) → kno (¬ p) (¬ q) h = 0 ===> 0 = kno (¬ p) (¬ q) (not_or_from_and h)
#testOptimize [ "DerivedProofAndNotOr_8" ] (norm-result: 1)
  ∀ (p q : Prop) (h : ¬ (¬ p ∨ ¬ q)), (p ∧ q) → kno (¬ p) (¬ q) h = 0 ===>
  ∀ (p q : Prop) (h : p ∧ q), 0 = kno (¬ p) (¬ q) (@Blaster.not_or_from_and p q h)

-- (fp x ∧ gp y) → kno (¬ fp x) (¬ gp y) h = 0 ===> 0 = kno (¬ fp x) (¬ gp y) (not_or_from_and h)
#testOptimize [ "DerivedProofAndNotOr_9" ] (norm-result: 1)
  ∀ (x y : Nat) (h : ¬ (¬ fp x ∨ ¬ gp y)), (fp x ∧ gp y) → kno (¬ fp x) (¬ gp y) h = 0 ===>
  ∀ (x y : Nat) (h : fp x ∧ gp y), 0 = kno (¬ fp x) (¬ gp y) (@Blaster.not_or_from_and (fp x) (gp y) h)

/-! Conjunction nested in a conjunction: `addNotAndFacts` is called on the inner conjunction, with
    the projection of the outer hypothesis as proof. -/

-- ((¬ p ∧ ¬ q) ∧ r) → (if h : p ∨ q then g else f h) = g ===> g = f (not_or_from_and_not_not (And.right h))
#testOptimize [ "DerivedProofAndNotOr_10" ]
  ∀ (p q r : Prop) [Decidable p] [Decidable q] (f : ¬ (p ∨ q) → Nat) (g : Nat),
    ((¬ p ∧ ¬ q) ∧ r) → (if h : p ∨ q then g else f h) = g ===>
  ∀ (p q r : Prop) (f : ¬ (p ∨ q) → Nat) (g : Nat) (h : r ∧ (¬ p ∧ ¬ q)),
    g = f (@Blaster.not_or_from_and_not_not p q (@And.right r (¬ p ∧ ¬ q) h))

-- (r ∧ (s ∧ (¬ p ∧ ¬ q))) → (if h : p ∨ q then g else f h) = g ===> g = f (not_or_from_and_not_not (And.right (And.right h)))
#testOptimize [ "DerivedProofAndNotOr_11" ]
  ∀ (p q r s : Prop) [Decidable p] [Decidable q] (f : ¬ (p ∨ q) → Nat) (g : Nat),
    (r ∧ (s ∧ (¬ p ∧ ¬ q))) → (if h : p ∨ q then g else f h) = g ===>
  ∀ (p q r s : Prop) (f : ¬ (p ∨ q) → Nat) (g : Nat) (h : r ∧ (s ∧ (¬ p ∧ ¬ q))),
    g = f (@Blaster.not_or_from_and_not_not p q (@And.right s (¬ p ∧ ¬ q) (@And.right r (s ∧ (¬ p ∧ ¬ q)) h)))

-- ((p ∧ ¬ q) ∧ r) → (if h : q ∨ ¬ p then g else f h) = g ===> g = f (not_or_from_and_not_right_comm (And.right h))
#testOptimize [ "DerivedProofAndNotOr_12" ]
  ∀ (p q r : Prop) [Decidable p] [Decidable q] (f : ¬ (q ∨ ¬ p) → Nat) (g : Nat),
    ((p ∧ ¬ q) ∧ r) → (if h : q ∨ ¬ p then g else f h) = g ===>
  ∀ (p q r : Prop) (f : ¬ (q ∨ ¬ p) → Nat) (g : Nat) (h : r ∧ (p ∧ ¬ q)),
    g = f (@Blaster.not_or_from_and_not_right_comm p q (@And.right r (p ∧ ¬ q) h))

-- ((¬ c ∧ fp x) ∧ r) → (if h : c ∨ ¬ fp x then g else f h) = g ===> g = f (not_or_from_and_not_left (And.right h))
#testOptimize [ "DerivedProofAndNotOr_13" ]
  ∀ (x : Nat) (c r : Prop) [Decidable c] [Decidable (fp x)] (f : ¬ (c ∨ ¬ fp x) → Nat) (g : Nat),
    ((¬ c ∧ fp x) ∧ r) → (if h : c ∨ ¬ fp x then g else f h) = g ===>
  ∀ (x : Nat) (c r : Prop) (f : ¬ (c ∨ ¬ fp x) → Nat) (g : Nat) (h : r ∧ (¬ c ∧ fp x)),
    g = f (@Blaster.not_or_from_and_not_left c (fp x) (@And.right r (¬ c ∧ fp x) h))

end Tests.DerivedFacts
