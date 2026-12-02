import Lean
import Tests.Utils

open Lean Elab Command Term

namespace Test.OptimizeDITE
/-! ## Test objectives to validate normalization and simplification rules on `dite` -/

/-! Test cases for simplification rule ``dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==> e1 (if e1 =ₚₜᵣ e2)`. -/

-- ∀ (c : Bool) (a : Prop) (f : c → Prop → Prop),
--   if h : c then ((f h a) ∧ (¬ f h a)) ∨ a else a ===>
-- ∀ (a : Prop), a
#testOptimize [ "DIteAbsorption_1", proof ]
  ∀ (c : Bool) (a : Prop) (f : c → Prop → Prop),
    if h : c then ((f h a) ∧ (¬ f h a)) ∨ a else a ===>
  ∀ (a : Prop), a

-- ∀ (c a : Prop) (f : c → Prop → Prop), [Decidable c] →
--   if h : c then ((f h a) ∧ ¬ (f h a)) ∨ a else a ===>
-- ∀ (a : Prop), a
#testOptimize [ "DIteAbsorption_2", proof ]
  ∀ (c a : Prop) (f : c → Prop → Prop), [Decidable c] →
    if h : c then ((f h a) ∧ ¬ (f h a)) ∨ a else a ===>
  ∀ (a : Prop), a

-- ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
--   if h : c then ((f h a) ∨ True) ∧ a ∧ b else b ∧ a ===>
-- ∀ (a b : Prop), a ∧ b
#testOptimize [ "DIteAbsorption_3", proof ]
  ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
    if h : c then ((f h a) ∨ True) ∧ a ∧ b else b ∧ a ===>
  ∀ (a b : Prop), a ∧ b

-- ∀ (c : Bool) (a : Prop) (f : ¬ c → Prop → Prop),
--   if h : c then ¬ (¬ a) else a ∧ ((f h c) ∨ True) ===>
-- ∀ (a : Prop), a
#testOptimize [ "DIteAbsorption_4", proof ]
  ∀ (c : Bool) (a : Prop) (f : ¬ c → Prop → Prop),
    if h : c then ¬ (¬ a) else a ∧ ((f h c) ∨ True) ===>
  ∀ (a : Prop), a

-- ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
--   let x := a ∧ b; let y := (¬ (¬ a)) ∧ b;
--   if h : c then ((f h a) ∨ True) ∧ x else y ===>
-- ∀ (a b : Prop), a ∧ b
#testOptimize [ "DIteAbsorption_5", proof ]
  ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
    let x := a ∧ b; let y := (¬ (¬ a)) ∧ b;
    if h : c then ((f h a) ∨ True) ∧ x else y ===>
  ∀ (a b : Prop), a ∧ b

-- ∀ (a c : Bool) (f : ¬ c → Bool → Bool),
--   if h : c then !(! a) else ((f h c) || true) && a ===>
-- ∀ (a : Bool), true = a
#testOptimize [ "DIteAbsorption_6", proof ]
  ∀ (a c : Bool) (f : ¬ c → Bool → Bool),
    if h : c then !(! a) else ((f h c) || true) && a ===>
  ∀ (a : Bool), true = a


-- ∀ (a b c : Bool) (f : ¬ c → Bool → Bool),
--   if h : c then (!(!a)) = !(!(!b)) else a = !b ∧ (True ∨ (f h a)) ===>
-- ∀ (a b : Bool), a = !b
#testOptimize [ "DIteAbsorption_7", proof ]
  ∀ (a b c : Bool) (f : ¬ c → Bool → Bool),
    if h : c then (!(!a)) = !(!(!b)) else a = !b ∧ (True ∨ (f h a)) ===>
  ∀ (a b : Bool), a = !b

-- ∀ (c : Bool) (x y : Nat) (f : ¬ c → Nat → Nat),
--   (if h : c then (x + 40) - 40 else (0 - (f h y)) + x) < y ===>
-- ∀ (x y : Nat), x < y
#testOptimize [ "DIteAbsorption_8", proof ]
  ∀ (c : Bool) (x y : Nat) (f : ¬ c → Nat → Nat),
    (if h : c then (x + 40) - 40 else (0 - (f h y)) + x) < y ===>
  ∀ (x y : Nat), x < y

-- ∀ (c : Bool) (f : c → Int → Int),
--   if h : c then ∀ (x y : Int), x > (0 * (f h x)) + y else ∀ (z y : Int), y < z ===>
-- ∀ (x y : Int), y < x
#testOptimize [ "DIteAbsorption_9", proof ]
  ∀ (c : Bool) (f : c → Int → Int),
    if h : c then ∀ (x y : Int), x > (0 * (f h x)) + y else ∀ (z y : Int), y < z ===>
  ∀ (x y : Int), y < x

-- ∀ (c p q : Bool) (a b : Prop) (f : c → Prop → Prop),
--   let x := if ¬ (p = q) then a else b;
--   let y := if (q = p) then b else a;
--   if h : c then (¬ (f h a) ∧ False) ∨ x else y ===>
-- ∀ (p q : Bool) (a b : Prop), Blaster.dite' (p = q) (λ _ => b) (λ _ => a)
#testOptimize [ "DIteAbsorption_10", proof ]
  ∀ (c p q : Bool) (a b : Prop) (f : c → Prop → Prop),
    let x := if ¬ (p = q) then a else b;
    let y := if (q = p) then b else a;
    if h : c then (¬ (f h a) ∧ False) ∨ x else y ===>
  ∀ (p q : Bool) (a b : Prop), Blaster.dite' (p = q) (λ _ => b) (λ _ => a)


-- ∀ (c : Bool) (a : Prop) (f : c → Prop → Prop),
--   (if h : c then ((f h a) ∨ True) ∧ a else a) = a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_11", proof ]
  ∀ (c : Bool) (a : Prop) (f : c → Prop → Prop),
    (if h : c then ((f h a) ∨ True) ∧ a else a) = a ===> True

-- ∀ (c a : Prop) (f : c → Prop → Prop), [Decidable c] →
--   (if h : c then ((f h a) ∨ True) ∧ a else a) = a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_12", proof ]
  ∀ (c a : Prop) (f : c → Prop → Prop), [Decidable c] →
    (if h : c then ((f h a) ∨ True) ∧ a else a) = a ===> True

-- ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
--  (if h : c then ((f h a) ∨ True) ∧ a ∧ b else b ∧ a) = (a ∧ b) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_13", proof ]
  ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
   (if h : c then ((f h a) ∨ True) ∧ a ∧ b else b ∧ a) = (a ∧ b) ===> True

-- ∀ (c : Bool) (a : Prop) (f : ¬ c → Prop → Prop),
--   (if h : c then ¬ (¬ a) else ((f h c) ∨ True) ∧ a) = a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_14", proof ]
  ∀ (c : Bool) (a : Prop) (f : ¬ c → Prop → Prop),
    (if h : c then ¬ (¬ a) else ((f h c) ∨ True) ∧ a) = a ===> True

-- ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
--   let x := a ∧ b; let y := (¬ (¬ a)) ∧ b;
--   (if h : c then ((f h a) ∨ True) ∧ x else y) = (a ∧ b) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_15", proof ]
  ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
    let x := a ∧ b; let y := (¬ (¬ a)) ∧ b;
    (if h : c then ((f h a) ∨ True) ∧ x else y) = (a ∧ b) ===> True

-- ∀ (a c : Bool) (f : ¬ c → Bool → Bool),
--   (if h : c then !(! a) else ((f h c) || true) && a) = a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_16", proof ]
  ∀ (a c : Bool) (f : ¬ c → Bool → Bool),
    (if h : c then !(! a) else ((f h c) || true) && a) = a ===> True

-- ∀ (a b c : Bool) (f : ¬ c → Bool → Bool),
--   (if h : c then (!(!a)) = !(!(!b)) else a = !b ∧ (True ∨ (f h a))) = (a = !b) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_17", proof ]
  ∀ (a b c : Bool) (f : ¬ c → Bool → Bool),
    (if h : c then (!(!a)) = !(!(!b)) else a = !b ∧ (True ∨ (f h a))) = (a = !b) ===> True

-- ∀ (c : Bool) (x y : Nat) (f : ¬ c → Nat → Nat),
--   ((if h : c then (x + 40) - 40 else (0 - (f h y)) + x) < y) = (x < y) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_18", proof ]
  ∀ (c : Bool) (x y : Nat) (f : ¬ c → Nat → Nat),
    ((if h : c then (x + 40) - 40 else (0 - (f h y)) + x) < y) = (x < y) ===> True

-- ∀ (c : Bool) (f : c → Int → Int),
--   (if h : c then ∀ (x y : Int), x > (0 * (f h x)) + y else ∀ (z y : Int), y < z) =
--   ∀ (x y : Int), y < x ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_19", proof ]
  ∀ (c : Bool) (f : c → Int → Int),
    (if h : c then ∀ (x y : Int), x > (0 * (f h x)) + y else ∀ (z y : Int), y < z) =
    ∀ (x y : Int), y < x ===> True

-- ∀ (c p q : Bool) (a b : Prop) (f : c → Prop → Prop),
--   let x := if ¬ (p = q) then a else b;
--   let y := if (q = p) then b else a;
--   (if h : c then (¬ (f h a) ∧ False) ∨ x else y) = (if p = q then b else a) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteAbsorption_20", proof ]
  ∀ (c p q : Bool) (a b : Prop) (f : c → Prop → Prop),
    let x := if ¬ (p = q) then a else b;
    let y := if (q = p) then b else a;
    (if h : c then (¬ (f h a) ∧ False) ∨ x else y) = (if p = q then b else a) ===> True

-- ∀ (c d : Bool) (a b : Prop) (f : c → d → Prop → Prop)
--   (_g : (h1 : c) → (h2 : d) → f h1 h2 a → Prop),
--   if h1 : c then (if h2 : d then ((f h1 h2 a) ∨ True) ∧ a ∧ b else b ∧ a) else b ∧ a ===>
-- ∀ (a b : Prop), a ∧ b
-- Test case to validate a function binder with several proof domains, which `_g` mentions
#testOptimize [ "DIteAbsorption_21", proof ]
  ∀ (c d : Bool) (a b : Prop) (f : c → d → Prop → Prop)
    (_g : (h1 : c) → (h2 : d) → f h1 h2 a → Prop),
    if h1 : c then (if h2 : d then ((f h1 h2 a) ∨ True) ∧ a ∧ b else b ∧ a) else b ∧ a ===>
  ∀ (a b : Prop), a ∧ b

-- ∀ (c : Bool) (a b : Prop) (f : (e : Bool) → e → Prop → Prop)
--   (_g : (e : Bool) → (h : e) → f e h a → Prop),
--   if h1 : c then ((f c h1 a) ∨ True) ∧ a ∧ b else b ∧ a ===>
-- ∀ (a b : Prop), a ∧ b
-- Test case to validate a proof domain that depends on the binder before it, which `_g` mentions
#testOptimize [ "DIteAbsorption_22", proof ]
  ∀ (c : Bool) (a b : Prop) (f : (e : Bool) → e → Prop → Prop)
    (_g : (e : Bool) → (h : e) → f e h a → Prop),
    if h1 : c then ((f c h1 a) ∨ True) ∧ a ∧ b else b ∧ a ===>
  ∀ (a b : Prop), a ∧ b

-- ∀ (c d : Bool) (a b : Prop) (f : (h : c) → d → (h = h) → Prop)
--   (_g : (h : c) → (h2 : d) → f h h2 rfl → Prop),
--   if h1 : c then (if h2 : d then ((f h1 h2 rfl) ∨ True) ∧ a ∧ b else b ∧ a) else b ∧ a ===>
-- ∀ (a b : Prop), a ∧ b
-- Test case to validate a proof binder the rest depends on until `h = h` is rewritten
#testOptimize [ "DIteAbsorption_23", proof ]
  ∀ (c d : Bool) (a b : Prop) (f : (h : c) → d → (h = h) → Prop)
    (_g : (h : c) → (h2 : d) → f h h2 rfl → Prop),
    if h1 : c then (if h2 : d then ((f h1 h2 rfl) ∨ True) ∧ a ∧ b else b ∧ a) else b ∧ a ===>
  ∀ (a b : Prop), a ∧ b

-- ∀ (c d : Bool) (a b : Prop) (q : ¬ (true = d) → Prop)
--   (f : (h : c) → (if h' : ¬ (true = d) then q h' else b) → (h = h) → Prop)
--   (_g : (h : c) → (h2 : if h' : ¬ (true = d) then q h' else b) → f h h2 rfl → Prop),
--   (∀ (h1 : c) (h2 : if h' : ¬ (true = d) then q h' else b), ((f h1 h2 rfl) ∨ True)) ∧ a ===>
-- ∀ (a : Prop), a
-- Test case to validate a function binder whose domains are rewritten again in a later pass
#testOptimize [ "DIteAbsorption_24", proof ]
  ∀ (c d : Bool) (a b : Prop) (q : ¬ (true = d) → Prop)
    (f : (h : c) → (if h' : ¬ (true = d) then q h' else b) → (h = h) → Prop)
    (_g : (h : c) → (h2 : if h' : ¬ (true = d) then q h' else b) → f h h2 rfl → Prop),
    (∀ (h1 : c) (h2 : if h' : ¬ (true = d) then q h' else b), ((f h1 h2 rfl) ∨ True)) ∧ a ===>
  ∀ (a : Prop), a

-- ∀ (c d : Bool) (a b : Prop) (g0 : ¬ (true = c) → Prop)
--   (f : (if h : ¬ (true = c) then g0 h else b) → Prop → Prop)
--   (_k : ¬ (true = d) → (h1 : if h : ¬ (true = c) then g0 h else b) → f h1 a → Prop),
--   (∀ (h1 : if h : ¬ (true = c) then g0 h else b), (f h1 a ∨ True)) ∧ a ===>
-- ∀ (a : Prop), a
-- Test case to validate a later binder with its own record over a domain rewritten in a later pass
#testOptimize [ "DIteAbsorption_25", proof ]
  ∀ (c d : Bool) (a b : Prop) (g0 : ¬ (true = c) → Prop)
    (f : (if h : ¬ (true = c) then g0 h else b) → Prop → Prop)
    (_k : ¬ (true = d) → (h1 : if h : ¬ (true = c) then g0 h else b) → f h1 a → Prop),
    (∀ (h1 : if h : ¬ (true = c) then g0 h else b), (f h1 a ∨ True)) ∧ a ===>
  ∀ (a : Prop), a

-- ∀ (c d : Bool) (a b : Prop) (g0 : true = c → Prop)
--   (f : (Blaster.dite' (true = c ∧ True) (fun h => g0 h.1) fun _ => b) → Prop → Prop)
--   (_h0 : Blaster.dite' (true = c ∧ True) (fun h => g0 h.1) fun _ => b)
--   (_k : ¬ (true = d) → f _h0 a → Prop), a ===>
-- ∀ (c : Bool) (a b : Prop) (g0 : true = c → Prop)
--   (_h0 : Blaster.dite' (true = c) (fun h => g0 h) fun _ => b), a
-- Test case to validate a later binder with its own record over a hypothesis rewritten later
#testOptimize [ "DIteAbsorption_26", proof ]
  ∀ (c d : Bool) (a b : Prop) (g0 : true = c → Prop)
    (f : (Blaster.dite' (true = c ∧ True) (fun h => g0 h.1) fun _ => b) → Prop → Prop)
    (_h0 : Blaster.dite' (true = c ∧ True) (fun h => g0 h.1) fun _ => b)
    (_k : ¬ (true = d) → f _h0 a → Prop), a ===>
  ∀ (c : Bool) (a b : Prop) (g0 : true = c → Prop)
    (_h0 : Blaster.dite' (true = c) (fun h => g0 h) fun _ => b), a



/-! Test cases to ensure that simplification rule
      ``dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==> e1 (if e1 =ₚₜᵣ e2)`
    is not applied wrongly.
-/

-- ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
--   if h : c then f h a else b ===>
-- ∀ (c : Bool) (a b : Prop) (f : true = c → Prop → Prop),
--   Blaster.dite' (true = c) (λ h : _ => f h a) (λ _ => b)
#testOptimize [ "DIteAbsorptionUnchanged_1", proof ]
  ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
    if h : c then f h a else b ===>
  ∀ (c : Bool) (a b : Prop) (f : true = c → Prop → Prop),
    Blaster.dite' (true = c) (λ h : _ => f h a) (λ _ => b)

-- ∀ (c a b : Prop) (f : c → Prop → Prop), [Decidable c] →
--   if h : c then (f h a) else b ===>
-- ∀ (c a b : Prop) (f : c → Prop → Prop),
--   Blaster.dite' c (λ h : _ => f h a) (λ _ => b)
#testOptimize [ "DIteAbsorptionUnchanged_2", proof ]
  ∀ (c a b : Prop) (f : c → Prop → Prop), [Decidable c] →
    if h : c then (f h a) else b ===>
  ∀ (c a b : Prop) (f : c → Prop → Prop),
    Blaster.dite' c (λ h : _ => f h a) (λ _ => b)

-- ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
--   if h : c then f h a ∧ b else ¬ a ∧ ¬ b ===>
-- ∀ (c : Bool) (a b : Prop) (f : true = c → Prop → Prop),
--   Blaster.dite' (true = c) (λ h : _ => b ∧ f h a) (λ _ => ¬ a ∧ ¬ b)
#testOptimize [ "DIteAbsorptionUnchanged_3", proof ]
  ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
    if h : c then f h a ∧ b else ¬ a ∧ ¬ b ===>
  ∀ (c : Bool) (a b : Prop) (f : true = c → Prop → Prop),
    Blaster.dite' (true = c) (λ h : _ => b ∧ f h a) (λ _ => ¬ a ∧ ¬ b)

-- ∀ (c : Bool) (a b : Prop) (f : ¬ c → Prop → Prop),
--   if h : c then ¬ (¬ a) else f h b ===>
-- ∀ (c : Bool) (a b : Prop) (f : false = c → Prop → Prop),
--   (∀ (h : false = c),  f h b) ∧ (true = c → a)
#testOptimize [ "DIteAbsorptionUnchanged_4", proof ]
  ∀ (c : Bool) (a b : Prop) (f : ¬ c → Prop → Prop),
    if h : c then ¬ (¬ a) else f h b ===>
  ∀ (c : Bool) (a b : Prop) (f : false = c → Prop → Prop),
    Blaster.dite' (true = c) (λ _ => a) (λ h : _ => f (Blaster.false_eq_of_not_true_eq h) b)

-- ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
--   let x := ¬ a ∧ ¬ b;
--   let y := (¬ (¬ a)) ∧ b;
--   if h : c then f h x else y ===>
-- ∀ (c : Bool) (a b : Prop) (f : true = c → Prop → Prop),
--  Blaster.dite' (true = c) (λ h : _ => f h (¬ a ∧ ¬ b)) (λ _ => a ∧ b)
#testOptimize [ "DIteAbsorptionUnchanged_5", proof ]
  ∀ (c : Bool) (a b : Prop) (f : c → Prop → Prop),
    let x := ¬ a ∧ ¬ b;
    let y := (¬ (¬ a)) ∧ b;
    if h : c then f h x else y ===>
  ∀ (c : Bool) (a b : Prop) (f : true = c → Prop → Prop),
    Blaster.dite' (true = c) (λ h : _ => f h (¬ a ∧ ¬ b)) (λ _ => a ∧ b)

-- ∀ (a b c : Bool) (f : ¬ c → Bool → Bool),
--   (if h : c then !(! a) else f h b) = true ===>
-- ∀ (a b c : Bool) (f : false = c → Bool → Bool),
--  Blaster.dite' (true = c) (λ _ => true = a) (λ h : _ => true = f (Blaster.false_eq_of_not_true_eq h) b)
--   (∀ (h : false = c), true = f h b) ∧ (true = c → true = a)
#testOptimize [ "DIteAbsorptionUnchanged_6", proof ]
  ∀ (a b c : Bool) (f : ¬ c → Bool → Bool),
    (if h : c then !(! a) else f h b) = true ===>
  ∀ (a b c : Bool) (f : false = c → Bool → Bool),
    Blaster.dite' (true = c) (λ _ => true = a) (λ h : _ => true = f (Blaster.false_eq_of_not_true_eq h) b)

-- ∀ (a b c d: Bool) (f : ¬ c → Bool → Bool),
--   if h : c then (!(!a)) = !(!(!b)) else (f h b) = !d ===>
-- ∀ (a b c d : Bool) (f : false = c → Bool → Bool),
--   (∀ (h : false = c), (!d) = f h b) ∧ (true = c → a = !b)
#testOptimize [ "DIteAbsorptionUnchanged_7", proof ]
  ∀ (a b c d: Bool) (f : ¬ c → Bool → Bool),
    if h : c then (!(!a)) = !(!(!b)) else (f h b) = !d ===>
  ∀ (a b c d : Bool) (f : false = c → Bool → Bool),
    Blaster.dite' (true = c) (λ _ => a = !b) (λ h : _ => (!d) = f (Blaster.false_eq_of_not_true_eq h) b)

-- ∀ (c : Bool) (x y z : Nat) (f : ¬ c → Nat → Nat),
--  (if h : c then (x + 40) - 40 else f h y) < z ===>
-- ∀ (c : Bool) (x y z : Nat) (f : ¬ c → Nat → Nat),
--  Blaster.dite' (true = c) (fun _ => x) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) y) < z
#testOptimize [ "DIteAbsorptionUnchanged_8", proof ]
  ∀ (c : Bool) (x y z : Nat) (f : ¬ c → Nat → Nat),
    (if h : c then (x + 40) - 40 else f h y) < z ===>
  ∀ (c : Bool) (x y z : Nat) (f : false = c → Nat → Nat),
    Blaster.dite' (true = c) (fun _ => x) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) y) < z

-- ∀ (c : Bool) (f : c → Int → Int),
--   if h : c then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
-- ∀ (c : Bool) (f : true = c → Int → Int),
-- Blaster.dite' (true = c)
--  (λ h : _ => ∀ (x y : Int), y < f h x)
--  (λ _ => ∀ (z y : Int), z < y)
#testOptimize [ "DIteAbsorptionUnchanged_9", proof ]
  ∀ (c : Bool) (f : c → Int → Int),
    if h : c then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
  ∀ (c : Bool) (f : true = c → Int → Int),
    Blaster.dite' (true = c)
     (λ h : _ => ∀ (x y : Int), y < f h x)
     (λ _ => ∀ (z y : Int), z < y)


/-! Test cases for simplification rule `dite True (fun h : True => e1) (fun h : False => e2)` ==> e1`. -/

-- ∀ (a b : Prop) (f : ¬ True → Prop → Prop),
-- if h : True then a else f h b ===> ∀ (a : Prop), a
#testOptimize [ "DIteTrueCond_1", proof ]
  ∀ (a b : Prop) (f : ¬ True → Prop → Prop),
  if h : True then a else f h b ===> ∀ (a : Prop), a

-- ∀ (a b : Bool) (f : ¬ True → Bool → Bool), if h : True then !a else f h b ===>
-- ∀ (a : Bool), false = a
#testOptimize [ "DIteTrueCond_2", proof ]
  ∀ (a b : Bool) (f : ¬ True → Bool → Bool), if h : True then !a else f h b ===>
  ∀ (a : Bool), false = a

-- ∀ (x y z : Nat) (f : ¬ True → Nat → Nat),
--   (if h : True then (x + 40) - 40 else f h y) < z ===>
-- ∀ (x z : Nat), x < z
#testOptimize [ "DIteTrueCond_3", proof ]
  ∀ (x y z : Nat) (f : ¬ True → Nat → Nat),
    (if h : True then (x + 40) - 40 else f h y) < z ===>
  ∀ (x z : Nat), x < z

-- ∀ (f : ¬ True → Int → Int),
--   if h : True then ∀ (x y : Int), x > y else ∀ (z y : Int), f h y > z ===>
-- ∀ (x y : Int), y < x
#testOptimize [ "DIteTrueCond_4", proof ]
  ∀ (f : ¬ True → Int → Int),
    if h : True then ∀ (x y : Int), x > y else ∀ (z y : Int), f h y > z ===>
  ∀ (x y : Int), y < x

-- ∀ (c : Bool) (a b : Prop) (f : ¬ ((! c) || c) → Prop → Prop),
--   if h : (! c) || c then a else f h b ===>
-- ∀ (a : Prop), a
#testOptimize [ "DIteTrueCond_5", proof ]
  ∀ (c : Bool) (a b : Prop) (f : ¬ ((! c) || c) → Prop → Prop),
    if h : (! c) || c then a else f h b ===>
  ∀ (a : Prop), a

-- ∀ (c a b : Prop) (f : ¬ (¬ c ∨ c) → Prop → Prop), [Decidable c] →
--   if h : (¬ c ∨ c) then a else f h b ===>
-- ∀ (a : Prop), a
#testOptimize [ "DIteTrueCond_6", proof ]
  ∀ (c a b : Prop) (f : ¬ (¬ c ∨ c) → Prop → Prop), [Decidable c] →
    if h : (¬ c ∨ c) then a else f h b ===>
  ∀ (a : Prop), a

-- ∀ (a : Bool) (b c : Prop),
--   let x := a || a; let y := ! a || x;
--   ∀ (f : ¬ y → Prop → Prop),
--     if h : y then b else f h c ===>
-- ∀ (b : Prop), b
#testOptimize [ "DIteTrueCond_7", proof ]
  ∀ (a : Bool) (b c : Prop),
    let x := a || a; let y := ! a || x;
    ∀ (f : ¬ y → Prop → Prop),
      if h : y then b else f h c ===>
  ∀ (b : Prop), b

-- ∀ (a b : Prop) (f : ¬ True → Prop → Prop),
--   (if h : True then a else f h b) = a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteTrueCond_8", proof ]
  ∀ (a b : Prop) (f : ¬ True → Prop → Prop),
    (if h : True then a else f h b) = a ===> True

-- ∀ (a b : Bool) (f : ¬ True → Bool → Bool),
--   (if h : True then !a else f h b) = !a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteTrueCond_9", proof ]
  ∀ (a b : Bool) (f : ¬ True → Bool → Bool),
    (if h : True then !a else f h b) = !a ===> True

-- ∀ (x y z : Nat) (f : ¬ True → Nat → Nat),
--   ((if h : True then (x + 40) - 40 else f h y) < z) = (x < z) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteTrueCond_10", proof ]
  ∀ (x y z : Nat) (f : ¬ True → Nat → Nat),
    ((if h : True then (x + 40) - 40 else f h y) < z) = (x < z) ===> True

-- ∀ (f : ¬ True → Int → Int),
--   (if h : True then ∀ (x y : Int), x > y else ∀ (z y : Int), f h y > z) =
--   ∀ (x y : Int), y < x ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteTrueCond_11", proof ]
  ∀ (f : ¬ True → Int → Int),
    (if h : True then ∀ (x y : Int), x > y else ∀ (z y : Int), f h y > z) =
    ∀ (x y : Int), y < x ===> True

-- ∀ (c : Bool) (a b : Prop) (f : ¬ ((! c) || c) → Prop → Prop),
--   (if h : (! c) || c then a else f h b) = a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteTrueCond_12", proof ]
  ∀ (c : Bool) (a b : Prop) (f : ¬ ((! c) || c) → Prop → Prop),
    (if h : (! c) || c then a else f h b) = a ===> True

-- ∀ (c a b : Prop) (f : ¬ (¬ c ∨ c) → Prop → Prop), [Decidable c] →
--   (if h : (¬ c ∨ c) then a else f h b) = a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteTrueCond_13", proof ]
  ∀ (c a b : Prop) (f : ¬ (¬ c ∨ c) → Prop → Prop), [Decidable c] →
    (if h : (¬ c ∨ c) then a else f h b) = a ===> True

-- ∀ (a : Bool) (b c : Prop),
--   let x := a || a; let y := ! a || x;
--   ∀ (f : ¬ y → Prop → Prop),
--     (if h : y then b else f h c) = b ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteTrueCond_14", proof ]
   ∀ (a : Bool) (b c : Prop),
     let x := a || a; let y := ! a || x;
     ∀ (f : ¬ y → Prop → Prop),
       (if h : y then b else f h c) = b ===> True


/-! Test cases for simplification rule `dite False (fun h : True => e1) (fun h : False => e2)` ==> e2`. -/

-- ∀ (a b : Prop) (f : False → Prop → Prop),
--   if h : False then f h a else b ===> ∀ (b : Prop), b
#testOptimize [ "DIteFalseCond_1", proof ]
  ∀ (a b : Prop) (f : False → Prop → Prop),
    if h : False then f h a else b ===> ∀ (b : Prop), b

-- ∀ (a b : Bool) (f : False → Bool → Bool),
--   if h : False then f h !a else b ===>
-- ∀ (b : Bool), true = b
#testOptimize [ "DIteFalseCond_2", proof ]
  ∀ (a b : Bool) (f : False → Bool → Bool), if h : False then f h !a else b ===>
  ∀ (b : Bool), true = b

-- ∀ (x y z : Nat) (f : False → Nat → Nat), (if h : False then (f h x + 40) - 40 else y) < z ===>
-- ∀ (y z : Nat), y < z
#testOptimize [ "DIteFalseCond_3", proof ]
  ∀ (x y z : Nat) (f : False → Nat → Nat), (if h : False then (f h x + 40) - 40 else y) < z ===>
  ∀ (y z : Nat), y < z

-- ∀ (f : False → Int → Int),
--   if h : False then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
-- ∀ (z y : Int), z < y
#testOptimize [ "DIteFalseCond_4", proof ]
  ∀ (f : False → Int → Int),
    if h : False then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
  ∀ (z y : Int), z < y

-- ∀ (c : Bool) (a b : Prop) (f : (! c) && c → Prop → Prop),
--   if h : (! c) && c then f h a else b ===>
-- ∀ (b : Prop), b
-- ∀ (c : Bool) (a b : Prop), if h : (! c && c) then a else b ===> ∀ (b : Prop), b
#testOptimize [ "DIteFalseCond_5", proof ]
  ∀ (c : Bool) (a b : Prop) (f : (! c) && c → Prop → Prop),
    if h : (! c) && c then f h a else b ===>
  ∀ (b : Prop), b

-- ∀ (c a b : Prop) (f : ¬ c ∧ c → Prop → Prop), [Decidable c] →
--   if h : ¬ c ∧ c then f h a else b ===>
-- ∀ (b : Prop), b
#testOptimize [ "DIteFalseCond_6", proof ]
  ∀ (c a b : Prop) (f : ¬ c ∧ c → Prop → Prop), [Decidable c] →
    if h : ¬ c ∧ c then f h a else b ===>
  ∀ (b : Prop), b

-- ∀ (a : Bool) (b c : Prop),
--   let x := a && a; let y := ! a && x;
--   ∀ (f : y → Prop → Prop),
--     if h : y then f h b else c ===>
-- ∀ (c : Prop), c
#testOptimize [ "DIteFalseCond_7", proof ]
  ∀ (a : Bool) (b c : Prop),
    let x := a && a; let y := ! a && x;
    ∀ (f : y → Prop → Prop),
      if h : y then f h b else c ===>
  ∀ (c : Prop), c

-- ∀ (a b : Prop) (f : False → Prop → Prop),
--   (if h : False then f h a else b) = b ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseCond_8", proof ]
  ∀ (a b : Prop) (f : False → Prop → Prop),
    (if h : False then f h a else b) = b ===> True

-- ∀ (a b : Bool) (f : False → Bool → Bool),
--   (if h : False then f h !a else b) = b ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseCond_9", proof ]
  ∀ (a b : Bool) (f : False → Bool → Bool),
    (if h : False then f h !a else b) = b ===> True

-- ∀ (x y z : Nat) (f : False → Nat → Nat),
--   ((if h : False then (f h x + 40) - 40 else y) < z) = (y < z) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseCond_10", proof ]
  ∀ (x y z : Nat) (f : False → Nat → Nat),
    ((if h : False then (f h x + 40) - 40 else y) < z) = (y < z) ===> True

-- ∀ (f : False → Int → Int),
--   (if h : False then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z) =
--   ∀ (z y : Int), z < y ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseCond_11", proof ]
  ∀ (f : False → Int → Int),
    (if h : False then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z) =
    ∀ (z y : Int), z < y ===> True

-- ∀ (c : Bool) (a b : Prop) (f : (! c) && c → Prop → Prop),
--   (if h : (! c) && c then f h a else b) = b ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseCond_12", proof ]
  ∀ (c : Bool) (a b : Prop) (f : (! c) && c → Prop → Prop),
    (if h : (! c) && c then f h a else b) = b ===> True

-- ∀ (c a b : Prop) (f : ¬ c ∧ c → Prop → Prop), [Decidable c] →
--   (if h : ¬ c ∧ c then f h a else b) = b ===> True
#testOptimize [ "DIteFalseCond_13", proof ]
  ∀ (c a b : Prop) (f : ¬ c ∧ c → Prop → Prop), [Decidable c] →
    (if h : ¬ c ∧ c then f h a else b) = b ===> True

-- ∀ (a : Bool) (b c : Prop),
--   let x := a && a; let y := ! a && x;
--   ∀ (f : y → Prop → Prop),
--      (if h : y then f h b else c) = c ===> True
#testOptimize [ "DIteFalseCond_14", proof ]
  ∀ (a : Bool) (b c : Prop),
    let x := a && a; let y := ! a && x;
    ∀ (f : y → Prop → Prop),
       (if h : y then f h b else c) = c ===> True


/-! Test cases to ensure that the following simplification rules are not wrongly applied:
     - ``dite True (fun h : True => e1) (fun h : False => e2)` ==> e1`
     - \`dite False (fun h : True => e1) (fun h : False => e2)` ==> e2`
-/

-- ∀ (a b : Bool) (p q : Prop) (f : (! a || a) && b → Prop → Prop),
--   if h : (! a || a) && b then f h p else q ===>
-- ∀ (b : Bool) (p q : Prop) (f : true = b → Prop → Prop),
--   Blaster.dite' (true = b) (λ h : _ => f h p) (λ _ => q)
#testOptimize [ "DIteCondUnchanged_1", proof ]
  ∀ (a b : Bool) (p q : Prop) (f : (! a || a) && b → Prop → Prop),
    if h : (! a || a) && b then f h p else q ===>
  ∀ (b : Bool) (p q : Prop) (f : true = b → Prop → Prop),
    Blaster.dite' (true = b) (λ h : _ => f h p) (λ _ => q)

-- ∀ (a b c d : Bool) (f : (b && !b) || a → Bool → Bool),
--   (if h : (b && !b) || a then f h c else d) = true ===>
-- ∀ (a c d : Bool) (f : true = a → Bool → Bool),
--  Blaster.dite' (true = a) (λ h : _ => true = f h c) (λ _ => true = d)
#testOptimize [ "DIteCondUnchanged_2", proof ]
  ∀ (a b c d : Bool) (f : (b && !b) || a → Bool → Bool),
    (if h : (b && !b) || a then f h c else d) = true ===>
  ∀ (a c d : Bool) (f : true = a → Bool → Bool),
    Blaster.dite' (true = a) (λ h : _ => true = f h c) (λ _ => true = d)

-- ∀ (a b : Bool) (x y z : Nat) (f : b && (a || !a) → Nat → Nat),
--   (if h : b && (a || !a) then (f h x + 40) - 40 else y) < z ===>
-- ∀ (b : Bool) (x y z : Nat) (f : true = b → Nat → Nat),
--   Blaster.dite' (true = b) (fun h : _ => f h x) (fun _ => y) < z
#testOptimize [ "DIteCondUnchanged_3", proof ]
  ∀ (a b : Bool) (x y z : Nat) (f : b && (a || !a) → Nat → Nat),
    (if h : b && (a || !a) then (f h x + 40) - 40 else y) < z ===>
  ∀ (b : Bool) (x y z : Nat) (f : true = b → Nat → Nat),
    Blaster.dite' (true = b) (fun h : _ => f h x) (fun _ => y) < z

-- ∀ (a b p q : Prop) (f : (¬ a ∨ a) ∧ b → Prop → Prop), [Decidable a] → [Decidable b] →
--   if h : (¬ a ∨ a) ∧ b then f h p else q ===>
-- ∀ (b p q : Prop) (f : b → Prop → Prop), Blaster.dite' b (λ h : _ => f h p) (λ _ => q)
#testOptimize [ "DIteCondUnchanged_4", proof ]
  ∀ (a b p q : Prop) (f : (¬ a ∨ a) ∧ b → Prop → Prop), [Decidable a] → [Decidable b] →
    if h : (¬ a ∨ a) ∧ b then f h p else q ===>
  ∀ (b p q : Prop) (f : b → Prop → Prop),
    Blaster.dite' b (λ h : _ => f h p) (λ _ => q)

-- ∀ (a b : Prop) (c d : Bool) (f : (b ∧ ¬ b) ∨ a → Bool → Bool),
--   [Decidable a] → [Decidable b] → (if h : (b ∧ ¬ b) ∨ a then f h c else d) = true ===>
-- ∀ (a : Prop) (c d : Bool) (f : a → Bool → Bool),
--   Blaster.dite' a (λ h : _ => true = f h c) (λ _ => true = d)
#testOptimize [ "DIteCondUnchanged_5", proof ]
  ∀ (a b : Prop) (c d : Bool) (f : (b ∧ ¬ b) ∨ a → Bool → Bool),
    [Decidable a] → [Decidable b] → (if h : (b ∧ ¬ b) ∨ a then f h c else d) = true ===>
  ∀ (a : Prop) (c d : Bool) (f : a → Bool → Bool),
    Blaster.dite' a (λ h : _ => true = f h c) (λ _ => true = d)

-- ∀ (a b : Prop) (x y z : Nat) (f : b ∧ (a ∨ ¬ a) → Nat → Nat),
--   [Decidable a] → [Decidable b] → (if h : b ∧ (a ∨ ¬ a) then (f h x + 40) - 40 else y) < z ===>
-- ∀ (b : Prop) (x y z : Nat) (f : b → Nat → Nat),
--   Blaster.dite' b (fun h : _ => f h x) (fun _ => y) < z
#testOptimize [ "DIteCondUnchanged_6", proof ]
  ∀ (a b : Prop) (x y z : Nat) (f : b ∧ (a ∨ ¬ a) → Nat → Nat),
    [Decidable a] → [Decidable b] → (if h : b ∧ (a ∨ ¬ a) then (f h x + 40) - 40 else y) < z ===>
  ∀ (b : Prop) (x y z : Nat) (f : b → Nat → Nat),
    Blaster.dite' b (fun h : _ => f h x) (fun _ => y) < z


/-! Test cases for simplification rule:
       ``dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==>
         `dite c' (fun h : c' => e2) (fun h : ¬ c' => e1)` (if c = ¬ c')`.
-/

-- ∀ (a b c : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   if h : ¬ c then f h a else b ===>
-- ∀ (a b c : Prop) (f : ¬ c → Prop → Prop),
--   Blaster.dite' c (λ _ => b) (λ h : _ => f h a)
#testOptimize [ "DIteNegCond_1", proof ]
  ∀ (a b c : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    if h : ¬ c then f h a else b ===>
  ∀ (a b c : Prop) (f : ¬ c → Prop → Prop),
    Blaster.dite' c (λ _ => b) (λ h : _ => f h a)

-- ∀ (c : Prop) (a b : Bool) (f : ¬ c → Bool → Bool), [Decidable c] →
--   (if h : ¬ c then f h a else b) = true ===>
-- ∀ (c : Prop) (a b : Bool) (f : ¬ c → Bool → Bool),
--    Blaster.dite' c (λ _ => true = b) (λ h : _ => true = f h a)
#testOptimize [ "DIteNegCond_2", proof ]
  ∀ (c : Prop) (a b : Bool) (f : ¬ c → Bool → Bool), [Decidable c] →
    (if h : ¬ c then f h a else b) = true ===>
  ∀ (c : Prop) (a b : Bool) (f : ¬ c → Bool → Bool),
    Blaster.dite' c (λ _ => true = b) (λ h : _ => true = f h a)

-- ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat), [Decidable c] →
--   (if h : ¬ c then f h x else y) < z ===>
-- ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat),
--   Blaster.dite' c (fun _ => y) (fun h : _ => f h x) < z
#testOptimize [ "DIteNegCond_3", proof ]
  ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat), [Decidable c] →
    (if h : ¬ c then f h x else y) < z ===>
  ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat),
    Blaster.dite' c (fun _ => y) (fun h : _ => f h x) < z

-- ∀ (c : Prop) (f : ¬ c → Int → Int), [Decidable c] →
--   if h : ¬ c then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
-- ∀ (c : Prop) (f : ¬ c → Int → Int),
--   (c → ∀ (z y : Int), z < y) ∧ (∀ (h : ¬ c), ∀ (x y : Int), y < f h x)
#testOptimize [ "DIteNegCond_4", proof ]
  ∀ (c : Prop) (f : ¬ c → Int → Int), [Decidable c] →
    if h : ¬ c then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
  ∀ (c : Prop) (f : ¬ c → Int → Int),
    Blaster.dite' c (λ _ => ∀ (z y : Int), z < y) (λ h : _ => ∀ (x y : Int), y < f h x)

-- ∀ (c : Prop) (x y : Int) (f : c = False → Int → Int), [Decidable c] →
--   (if h : c = False then f h x else y) > x ===>
-- ∀ (c : Prop) (x y : Int) (f : ¬ c → Int → Int),
--   x < Blaster.dite' c (fun _ => y) (fun h : _ => f h x)
#testOptimize [ "DIteNegCond_5", proof ]
  ∀ (c : Prop) (x y : Int) (f : c = False → Int → Int), [Decidable c] →
    (if h : c = False then f h x else y) > x ===>
  ∀ (c : Prop) (x y : Int) (f : ¬ c → Int → Int),
    x < Blaster.dite' c (fun _ => y) (fun h : _ => f h x)

-- ∀ (a b : Prop) (x y : Int) (f : ¬ (a = b) → Int → Int), [Decidable a] → [Decidable b] →
--   (if h : ¬ (a = b) then f h x else y) > x ===>
-- ∀ (a b : Prop) (x y : Int) (f : ¬ (a = b) → Int → Int),
--   x < Blaster.dite' (a = b) (fun _ => y) (fun h : _ => f h x)
#testOptimize [ "DIteNegCond_6", proof ]
  ∀ (a b : Prop) (x y : Int) (f : ¬ (a = b) → Int → Int), [Decidable a] → [Decidable b] →
    (if h : ¬ (a = b) then f h x else y) > x ===>
  ∀ (a b : Prop) (x y : Int) (f : ¬ (a = b) → Int → Int),
    x < Blaster.dite' (a = b) (fun _ => y) (fun h : _ => f h x)

-- ∀ (c : Prop) (x y z : Nat) (f : ¬ (¬ (¬ c)) → Nat → Nat), [Decidable c] →
--   (if h : ¬ (¬ (¬ c)) then f h x else y) < z ===>
-- ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat),
--   Blaster.dite' c (fun _ => y) (fun h : _ => f h x) < z
#testOptimize [ "DIteNegCond_7", proof ]
  ∀ (c : Prop) (x y z : Nat) (f : ¬ (¬ (¬ c)) → Nat → Nat), [Decidable c] →
    (if h : ¬ (¬ (¬ c)) then f h x else y) < z ===>
  ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat),
    Blaster.dite' c (fun _ => y) (fun h : _ => f h x) < z

-- ∀ (a b c : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   (if h : ¬ c then f h a else b) = if h : c then b else f h a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteNegCond_8", proof ]
  ∀ (a b c : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    (if h : ¬ c then f h a else b) = if h : c then b else f h a ===> True

-- ∀ (c : Prop) (a b : Bool) (f : ¬ c → Bool → Bool), [Decidable c] →
--   (if h : ¬ c then f h a else b) = (if h : c then b else f h a) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteNegCond_9", proof ]
  ∀ (c : Prop) (a b : Bool) (f : ¬ c → Bool → Bool), [Decidable c] →
    (if h : ¬ c then f h a else b) = (if h : c then b else f h a) ===> True

-- ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat), [Decidable c] →
--   ((if h : ¬ c then f h x else y) < z) = ((if h : c then y else f h x) < z) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteNegCond_10", proof ]
  ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat), [Decidable c] →
    ((if h : ¬ c then f h x else y) < z) = ((if h : c then y else f h x) < z) ===> True

-- ∀ (c : Prop) (f : ¬ c → Int → Int), [Decidable c] →
--   (if h : ¬ c then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z) =
--   (if h : c then ∀ (z y : Int), y > z else ∀ (x y : Int), f h x > y) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteNegCond_11", proof ]
  ∀ (c : Prop) (f : ¬ c → Int → Int), [Decidable c] →
    (if h : ¬ c then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z) =
    (if h : c then ∀ (z y : Int), y > z else ∀ (x y : Int), f h x > y) ===> True

-- ∀ (c : Prop) (x y : Int), [Decidable c] →
--   (∀ (f : c = False → Int → Int), ((if h : c = False then f h x else y) > x)) =
--   ∀ (g : ¬ c → Int → Int), (x < (if h : c then y else g h x)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteNegCond_12", proof ]
  ∀ (c : Prop) (x y : Int), [Decidable c] →
    (∀ (f : c = False → Int → Int), ((if h : c = False then f h x else y) > x)) =
    ∀ (g : ¬ c → Int → Int), (x < (if h : c then y else g h x)) ===> True

-- ∀ (a b : Prop) (x y : Int), [Decidable a] → [Decidable b] →
--   (∀ (f : ¬ (a = b) → Int → Int), (if h : ¬ (a = b) then f h x else y) > x) =
--   (∀ (g : ¬ (a = b) → Int → Int), x < (if h : (a = b) then y else g h x)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteNegCond_13", proof ]
  ∀ (a b : Prop) (x y : Int), [Decidable a] → [Decidable b] →
    (∀ (f : ¬ (a = b) → Int → Int), (if h : ¬ (a = b) then f h x else y) > x) =
    (∀ (g : ¬ (a = b) → Int → Int), x < (if h : (a = b) then y else g h x)) ===> True

-- ∀ (c : Prop) (x y z : Nat), [Decidable c] →
--   (∀ (f : ¬ (¬ (¬ c)) → Nat → Nat), (if h : ¬ (¬ (¬ c)) then f h x else y) < z) =
--   (∀ (g : ¬ c → Nat → Nat), (if h : c then y else g h x) < z) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteNegCond_14", proof ]
  ∀ (c : Prop) (x y z : Nat), [Decidable c] →
    (∀ (f : ¬ (¬ (¬ c)) → Nat → Nat), (if h : ¬ (¬ (¬ c)) then f h x else y) < z) =
    (∀ (g : ¬ c → Nat → Nat), (if h : c then y else g h x) < z) ===> True


/-! Test cases to ensure that simplification rule:
       `dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==>
       `dite c' (fun h : c' => e2) (fun h : ¬ c' => e1)` (if c = ¬ c')`
    is not applied wrongly.
-/

-- ∀ (a b c : Prop) (f : ¬ (¬ c) → Prop → Prop), [Decidable c] →
--  if h : ¬ (¬ c) then f h a else b ===>
-- ∀ (a b c : Prop) (f : c → Prop → Prop),
--  Blaster.dite' c (λ h : _ => f h a) (λ _ =>  b)
#testOptimize [ "DIteNegCondUnchanged_1", proof ]
  ∀ (a b c : Prop) (f : ¬ (¬ c) → Prop → Prop), [Decidable c] →
      if h : ¬ (¬ c) then f h a else b ===>
  ∀ (a b c : Prop) (f : c → Prop → Prop),
    Blaster.dite' c (λ h : _ => f h a) (λ _ =>  b)

-- ∀ (c : Prop) (a b : Bool) (f : ¬ (¬ c) → Bool → Bool), [Decidable c] →
--   (if h : ¬ (¬ c) then f h a else b) = true ===>
-- ∀ (c : Prop) (a b : Bool) (f : c → Bool → Bool),
--   Blaster.dite' c (λ h : _ => true = f h a) (λ _ => true = b)
#testOptimize [ "DIteNegCondUnchanged_2", proof ]
  ∀ (c : Prop) (a b : Bool) (f : ¬ (¬ c) → Bool → Bool), [Decidable c] →
    (if h : ¬ (¬ c) then f h a else b) = true ===>
  ∀ (c : Prop) (a b : Bool) (f : c → Bool → Bool),
    Blaster.dite' c (λ h : _ => true = f h a) (λ _ => true = b)

-- ∀ (c : Prop) (x y z : Nat) (f : ¬ (¬ c) → Nat → Nat), [Decidable c] →
--   (if h : ¬ (¬ c) then f h x else y) < z ===>
-- ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat),
--   Blaster.dite' c (fun h : _ => f h x) (fun _ => y) < z
#testOptimize [ "DIteNegCondUnchanged_3", proof ]
  ∀ (c : Prop) (x y z : Nat) (f : ¬ (¬ c) → Nat → Nat), [Decidable c] →
    (if h : ¬ (¬ c) then f h x else y) < z ===>
  ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat),
    Blaster.dite' c (fun h : _ => f h x) (fun _ => y) < z

-- ∀ (c : Prop) (f : ¬ (¬ c) → Int → Int), [Decidable c] →
--   if h : ¬ (¬ c) then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
-- ∀ (c : Prop) (f : c → Int → Int),
--   Blaster.dite' c (λ h : _ => ∀ (x y : Int), y < f h x) (λ _ => ∀ (z y : Int), z < y)
#testOptimize [ "DIteNegCondUnchanged_4", proof ]
  ∀ (c : Prop) (f : ¬ (¬ c) → Int → Int), [Decidable c] →
    if h : ¬ (¬ c) then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
  ∀ (c : Prop) (f : c → Int → Int),
    Blaster.dite' c (λ h : _ => ∀ (x y : Int), y < f h x) (λ _ => ∀ (z y : Int), z < y)

-- ∀ (c : Prop) (x y : Int) (f : c = True → Int → Int), [Decidable c] →
--   (if h : c = True then f h x else y) > x ===>
-- ∀ (c : Prop) (x y : Int) (f : c → Int → Int),
--   x < Blaster.dite' c (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteNegCondUnchanged_5", proof ]
  ∀ (c : Prop) (x y : Int) (f : c = True → Int → Int), [Decidable c] →
    (if h : c = True then f h x else y) > x ===>
  ∀ (c : Prop) (x y : Int) (f : c → Int → Int),
    x < Blaster.dite' c (fun h : _ => f h x) (fun _ => y)

-- ∀ (a b : Prop) (x y : Int) (f : ¬ (¬ (a = b)) → Int → Int),
--   [Decidable a] → [Decidable b] →
--   (if h : ¬ (¬ (a = b)) then f h x else y) > x ===>
-- ∀ (a b : Prop) (x y : Int) (f : a = b → Int → Int),
--   x < Blaster.dite' (a = b) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteNegCondUnchanged_6", proof ]
  ∀ (a b : Prop) (x y : Int) (f : ¬ (¬ (a = b)) → Int → Int),
    [Decidable a] → [Decidable b] →
    (if h : ¬ (¬ (a = b)) then f h x else y) > x ===>
  ∀ (a b : Prop) (x y : Int) (f : a = b → Int → Int),
    x < Blaster.dite' (a = b) (fun h : _ => f h x) (fun _ => y)

-- ∀ (c : Prop) (x y z : Nat) (f : ¬ (¬ (¬ (¬ c))) → Nat → Nat), [Decidable c] →
--   (if h : ¬ (¬ (¬ (¬ c))) then f h x else y) < z ===>
-- ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat),
--   Blaster.dite' c (fun h : _ => f h x) (fun _ => y) < z
#testOptimize [ "DIteNegCondUnchanged_7", proof ]
  ∀ (c : Prop) (x y z : Nat) (f : ¬ (¬ (¬ (¬ c))) → Nat → Nat), [Decidable c] →
    (if h : ¬ (¬ (¬ (¬ c))) then f h x else y) < z ===>
  ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat),
    Blaster.dite' c (fun h : _ => f h x) (fun _ => y) < z


/-! Test cases for simplification rule
    ``dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==>
         `dite true = c' (fun h : true = c' => e2) (fun h : false = c' => e1)` (if c := false = c')`.
-/

-- ∀ (c : Bool) (p q : Prop) (f : c = false → Prop → Prop),
--   if h : c = false then f h p else q ===>
-- ∀ (c : Bool) (p q : Prop) (f : false = c → Prop → Prop),
--   Blaster.dite' (true = c) (λ _ => q) (λ h : _ => f (Blaster.false_eq_of_not_true_eq h) p)
#testOptimize [ "DIteFalseEqCond_1", proof ]
  ∀ (c : Bool) (p q : Prop) (f : c = false → Prop → Prop),
    if h : c = false then f h p else q ===>
  ∀ (c : Bool) (p q : Prop) (f : false = c → Prop → Prop),
    Blaster.dite' (true = c) (λ _ => q) (λ h : _ => f (Blaster.false_eq_of_not_true_eq h) p)

-- ∀ (a b c : Bool) (f : c = false → Bool → Bool),
--   (if h : c = false then f h a else b) = true ===>
-- ∀ (a b c : Bool) (f : false = c → Bool → Bool),
--  Blaster.dite' (true = c) (λ _ => true = b) (λ h : _ => true = f (Blaster.false_eq_of_not_true_eq h) a)
#testOptimize [ "DIteFalseEqCond_2", proof ]
  ∀ (a b c : Bool) (f : c = false → Bool → Bool),
    (if h : c = false then f h a else b) = true ===>
  ∀ (a b c : Bool) (f : false = c → Bool → Bool),
    Blaster.dite' (true = c) (λ _ => true = b) (λ h : _ => true = f (Blaster.false_eq_of_not_true_eq h) a)

--  ∀ (c : Bool) (x y : Nat) (f : c = false → Nat → Nat),
--   (if h : c = false then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Nat) (f : false = c → Nat → Nat),
--   x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)
#testOptimize [ "DIteFalseEqCond_3", proof ]
  ∀ (c : Bool) (x y : Nat) (f : c = false → Nat → Nat),
    (if h : c = false then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Nat) (f : false = c → Nat → Nat),
    x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)

-- ∀ (c : Bool) (f : c = false → Int → Int),
--   if h : c = false then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
-- ∀ (c : Bool) (f : false = c → Int → Int),
--  Blaster.dite' (true = c)
--  (λ _ => ∀ (z y : Int), z < y)
--  (λ h : _ => ∀ (x y : Int), y < f (Blaster.false_eq_of_not_true_eq h) x)
#testOptimize [ "DIteFalseEqCond_4", proof ]
  ∀ (c : Bool) (f : c = false → Int → Int),
    if h : c = false then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
  ∀ (c : Bool) (f : false = c → Int → Int),
    Blaster.dite' (true = c)
    (λ _ => ∀ (z y : Int), z < y)
    (λ h : _ => ∀ (x y : Int), y < f (Blaster.false_eq_of_not_true_eq h) x)

-- ∀ (c : Bool) (x y : Int) (f : !c → Int → Int), (if h : !c then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
--  x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)
#testOptimize [ "DIteFalseEqCond_5", proof ]
  ∀ (c : Bool) (x y : Int) (f : !c → Int → Int), (if h : !c then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
    x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)

-- ∀ (c : Bool) (x y : Int) (f : c == false → Int → Int),
--   (if h : c == false then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
--  x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)
#testOptimize [ "DIteFalseEqCond_6", proof ]
  ∀ (c : Bool) (x y : Int) (f : c == false → Int → Int), (if h : c == false then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
    x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)

-- ∀ (c : Bool) (x y : Int) (f : ! (! (! c)) → Int → Int),
--   (if h : ! (! (! c)) then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
--  x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)
#testOptimize [ "DIteFalseEqCond_7", proof ]
  ∀ (c : Bool) (x y : Int) (f : ! (! (! c)) → Int → Int), (if h : ! (! (! c)) then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
    x < Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)

-- ∀ (a b : Bool) (x y : Int) (f : a = (! b && b) → Int → Int),
--  (if h : a = (! b && b) then f h x else y) > x ===>
-- ∀ (a : Bool) (x y : Int),
--  x < Blaster.dite' (true = a) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)
#testOptimize [ "DIteFalseEqCond_8", proof ]
  ∀ (a b : Bool) (x y : Int) (f : a = (! b && b) → Int → Int),
    (if h : a = (! b && b) then f h x else y) > x ===>
  ∀ (a : Bool) (x y : Int) (f : false = a → Int → Int),
    x < Blaster.dite' (true = a) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)


-- ∀ (a : Bool) (m n : Int),
--   let x := a || a; let y := ! a || ! x;
--   ∀ (f : y → Int → Int),
--     (if h : y then f h m else n) > m ===>
-- ∀ (a : Bool) (m n : Int) (f : false = a → Int → Int),
--   m < Blaster.dite' (true = a) (fun _ => n) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) m)
#testOptimize [ "DIteFalseEqCond_9", proof ]
  ∀ (a : Bool) (m n : Int),
    let x := a || a; let y := ! a || ! x;
    ∀ (f : y → Int → Int), (if h : y then f h m else n) > m ===>
  ∀ (a : Bool) (m n : Int) (f : false = a → Int → Int),
    m < Blaster.dite' (true = a) (fun _ => n) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) m)

-- ∀ (c : Bool) (p q : Prop) (f : ¬ c = true → Prop → Prop),
--   (if h : ¬ c = true then f h p else q) = if h : c = true then q else f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_10", proof ]
  ∀ (c : Bool) (p q : Prop) (f : ¬ c = true → Prop → Prop),
    (if h : ¬ c = true then f h p else q) = if h : c = true then q else f h p ===> True

-- ∀ (a b c : Bool) (f : ¬ c = true → Bool → Bool),
--   (if h : ¬ c = true then f h a else b) = if h : c = true then b else f h a ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_11", proof ]
  ∀ (a b c : Bool) (f : ¬ c = true → Bool → Bool),
    (if h : ¬ c = true then f h a else b) = if h : c = true then b else f h a ===> True

-- ∀ (c : Bool) (x y : Nat) (f : ¬ c = true → Nat → Nat),
--   ((if h : ¬ c = true then f h x else y) > x) = (x < (if h : c = true then y else f h x)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_12", proof ]
  ∀ (c : Bool) (x y : Nat) (f : ¬ c = true → Nat → Nat),
    ((if h : ¬ c = true then f h x else y) > x) = (x < (if h : c = true then y else f h x)) ===> True

-- ∀ (c : Bool) (f : ¬ c = true → Int → Int),
--   (if h : ¬ c = true then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z) =
--   if h : c = true then ∀ (z y : Int), z < y else ∀ (x y : Int), y < f h x ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_13", proof ]
  ∀ (c : Bool) (f : ¬ c = true → Int → Int),
    (if h : ¬ c = true then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z) =
    if h : c = true then ∀ (z y : Int), z < y else ∀ (x y : Int), y < f h x ===> True


-- ∀ (c : Prop) (x y : Int) (f : ¬ c → Int → Int), [Decidable c] →
--   ((if h : ¬ c then f h x else y) > x) = (x < (if h : c then y else f h x)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_14", proof ]
  ∀ (c : Prop) (x y : Int) (f : ¬ c → Int → Int), [Decidable c] →
    ((if h : ¬ c then f h x else y) > x) = (x < (if h : c then y else f h x)) ===> True

-- ∀ (c : Bool) (x y : Int) (f : ¬ c == true → Int → Int),
--   ((if h : ¬ c == true then f h x else y) > x) = (x < (if h : c == true then y else f h x)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_15", proof ]
  ∀ (c : Bool) (x y : Int) (f : ¬ c == true → Int → Int),
    ((if h : ¬ c == true then f h x else y) > x) = (x < (if h : c == true then y else f h x)) ===> True

-- ∀ (c : Bool) (x y : Int) (f : ¬ ! (! (! c)) → Int → Int),
--   ((if h : ! (! (! c)) then x else f h y) > x) = (x < (if h : ¬ ! (! (! c)) then f h y else x)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_16", proof ]
  ∀ (c : Bool) (x y : Int) (f : ¬ ! (! (! c)) → Int → Int),
    ((if h : ! (! (! c)) then x else f h y) > x) = (x < (if h : ¬ ! (! (! c)) then f h y else x)) ===> True

-- ∀ (a b : Bool) (x y : Int),
--    let c := a = (! b && b);
--    ∀ (f : ¬ c → Int → Int),
--    ((if h : c then x else f h y) > x) = (x < (if h : ¬ c then f h y else x)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_17", proof ]
  ∀ (a b : Bool) (x y : Int),
     let c := a = (! b && b);
     ∀ (f : ¬ c → Int → Int),
     ((if h : c then x else f h y) > x) = (x < (if h : ¬ c then f h y else x)) ===> True

-- ∀ (a : Bool) (m n : Int),
--   let x := a || a; let y := ! a || ! x;
--   ∀ (f : ¬ y → Int → Int),
--   ((if h : y then m else f h n) > m) = (m < (if h : ¬ y then f h n else m)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteFalseEqCond_18", proof ]
  ∀ (a : Bool) (m n : Int),
    let x := a || a; let y := ! a || ! x;
    ∀ (f : ¬ y → Int → Int),
    ((if h : y then m else f h n) > m) = (m < (if h : ¬ y then f h n else m)) ===> True


/-! Test cases to ensure that simplification rule
       `dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==>
          `dite true = c' (fun h : true = c' => e2) (fun h : false = c' => e1)` (if c := false = c')`
    is not applied wrongly.
-/

-- ∀ (c : Bool) (p q : Prop) (f : c = true → Prop → Prop),
--   (if h : c = true then f h p else q) ===>
-- ∀ (c : Bool) (p q : Prop) (f : true = c → Prop → Prop),
--   Blaster.dite' (true = c) (λ h : _ => f h p) (λ _ => q)
#testOptimize [ "DIteFalseEqCondUnchanged_1", proof ]
  ∀ (c : Bool) (p q : Prop) (f : c = true → Prop → Prop),
    (if h : c = true then f h p else q) ===>
  ∀ (c : Bool) (p q : Prop) (f : true = c → Prop → Prop),
    Blaster.dite' (true = c) (λ h : _ => f h p) (λ _ => q)

-- ∀ (a b c : Bool) (f : c = true → Bool → Bool),
--   (if h : c = true then f h a else b) = true ===>
-- ∀ (a b c : Bool) (f : true = c → Bool → Bool),
--  Blaster.dite' (true = c) (λ h : _ => true = f h a) (λ _ => true = b)
#testOptimize [ "DIteFalseEqCondUnchanged_2", proof ]
  ∀ (a b c : Bool) (f : c = true → Bool → Bool),
    (if h : c = true then f h a else b) = true ===>
  ∀ (a b c : Bool) (f : true = c → Bool → Bool),
    Blaster.dite' (true = c) (λ h : _ => true = f h a) (λ _ => true = b)

-- ∀ (c : Bool) (x y : Nat) (f : c = true → Nat → Nat),
--  (if h : c = true then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Nat) (f : true = c → Nat → Nat),
--  x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteFalseEqCondUnchanged_3", proof ]
  ∀ (c : Bool) (x y : Nat) (f : c = true → Nat → Nat),
    (if h : c = true then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Nat) (f : true = c → Nat → Nat),
    x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)

-- ∀ (c : Bool) (f : c = true → Int → Int),
--   if h : c = true then ∀ (x y : Int), x > f h y else ∀ (z y : Int), y > z ===>
-- ∀ (c : Bool) (f : true = c → Int → Int),
--  Blaster.dite' (true = c)
--   (λ h : _ => ∀ (x y : Int), f h y < x)
--   (λ _ => ∀ (z y : Int), z < y)
#testOptimize [ "DIteFalseEqCondUnchanged_4", proof ]
  ∀ (c : Bool) (f : c = true → Int → Int),
    if h : c = true then ∀ (x y : Int), x > f h y else ∀ (z y : Int), y > z ===>
  ∀ (c : Bool) (f : true = c → Int → Int),
    Blaster.dite' (true = c)
      (λ h : _ => ∀ (x y : Int), f h y < x)
      (λ _ => ∀ (z y : Int), z < y)

-- ∀ (a b : Bool) (p q : Prop) (f : a = b → Prop → Prop),
--   (if h : a = b then f h p else q) ===>
-- ∀ (a b : Bool) (p q : Prop) (f : a = b → Prop → Prop),
--  Blaster.dite' (a = b) (λ h : _ => f h p) (λ _ => q)
#testOptimize [ "DIteFalseEqCondUnchanged_5", proof ]
  ∀ (a b : Bool) (p q : Prop) (f : a = b → Prop → Prop),
    (if h : a = b then f h p else q) ===>
  ∀ (a b : Bool) (p q : Prop) (f : a = b → Prop → Prop),
    Blaster.dite' (a = b) (λ h : _ => f h p) (λ _ => q)

-- ∀ (a b c d : Bool) (f : a = b → Bool → Bool),
--   (if h : a = b then f h c else d) = true ===>
-- ∀ (a b c d : Bool) (f : a = b → Bool → Bool),
--  Blaster.dite' (a = b) (λ h : _ => true = f h c) (λ _ => true = d)
#testOptimize [ "DIteFalseEqCondUnchanged_6", proof ]
  ∀ (a b c d : Bool) (f : a = b → Bool → Bool),
    (if h : a = b then f h c else d) = true ===>
  ∀ (a b c d : Bool) (f : a = b → Bool → Bool),
    Blaster.dite' (a = b) (λ h : _ => true = f h c) (λ _ => true = d)

-- ∀ (a b : Bool) (x y : Nat) (f : a = b → Nat → Nat),
--   (if h : a = b then f h x else y) > x ===>
-- ∀ (a b : Bool) (x y : Nat) (f : a = b → Nat → Nat),
--   x < Blaster.dite' (a = b) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteFalseEqCondUnchanged_7", proof ]
  ∀ (a b : Bool) (x y : Nat) (f : a = b → Nat → Nat),
    (if h : a = b then f h x else y) > x ===>
  ∀ (a b : Bool) (x y : Nat) (f : a = b → Nat → Nat),
    x < Blaster.dite' (a = b) (fun h : _ => f h x) (fun _ => y)

-- ∀ (c : Bool) (f : c = true → Int → Int),
--   if h : c = true then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
-- ∀ (c : Bool) (f : true = c → Int → Int),
-- Blaster.dite' (true = c)
--   (λ h : _ => ∀ (x y : Int), y < f h x)
--   (λ _ => ∀ (z y : Int), z < y)
#testOptimize [ "DIteFalseEqCondUnchanged_8", proof ]
  ∀ (c : Bool) (f : c = true → Int → Int),
    if h : c = true then ∀ (x y : Int), f h x > y else ∀ (z y : Int), y > z ===>
  ∀ (c : Bool) (f : true = c → Int → Int),
    Blaster.dite' (true = c)
      (λ h : _ => ∀ (x y : Int), y < f h x)
      (λ _ => ∀ (z y : Int), z < y)

-- ∀ (c : Bool) (x y : Int) (f : !(!c) → Int → Int), (if h : !(!c) then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
--  x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteFalseEqCondUnchanged_9", proof ]
  ∀ (c : Bool) (x y : Int) (f : !(!c) → Int → Int),
    (if h : !(!c) then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
    x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)

-- ∀ (c : Bool) (x y : Int) (f : c == true → Int → Int), (if h : c == true then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
--   x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteFalseEqCondUnchanged_10", proof ]
  ∀ (c : Bool) (x y : Int) (f : c == true → Int → Int),
    (if h : c == true then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
    x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)

-- ∀ (c : Bool) (x y : Int) (f : !(!(! (! c))) → Int → Int),
--  (if h : !(!(! (! c))) then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
--   x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteFalseEqCondUnchanged_11", proof ]
  ∀ (c : Bool) (x y : Int) (f : !(!(! (! c))) → Int → Int),
    (if h : !(! (! (! c))) then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
    x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)

-- ∀ (a b : Bool) (x y : Int) (f : a = (! b || b) → Int → Int),
--  (if h : a = (! b || b) then f h x else y) > x ===>
-- ∀ (a : Bool) (x y : Int) (f : true = a → Int → Int),
--  x < Blaster.dite' (true = a) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteFalseEqCondUnchanged_12", proof ]
  ∀ (a b : Bool) (x y : Int) (f : a = (! b || b) → Int → Int),
    (if h : a = (! b || b) then f h x else y) > x ===>
  ∀ (a : Bool) (x y : Int) (f : true = a → Int → Int),
    x < Blaster.dite' (true = a) (fun h : _ => f h x) (fun _ => y)

-- ∀ (a : Bool) (m n : Int),
--   let x := a && a; let y := a || x;
--   ∀ (f : y → Int → Int),
--     (if h : y then f h m else n) > m ===>
-- ∀ (a : Bool) (m n : Int) (f : true = a → Int → Int),
--  m < Blaster.dite' (true = a) (fun h : _ => f h m) (fun _ => n)
#testOptimize [ "DIteFalseEqCondUnchanged_13", proof ]
  ∀ (a : Bool) (m n : Int),
    let x := a && a; let y := a || x;
    ∀ (f : y → Int → Int), (if h : y then f h m else n) > m ===>
  ∀ (a : Bool) (m n : Int) (f : true = a → Int → Int),
    m < Blaster.dite' (true = a) (fun h : _ => f h m) (fun _ => n)


/-! Test cases for simplification rule
        ``dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==>
        (c → e1) ∧ (¬ c → e2) (if Type(e1) = Prop)`.
    NOTE: No more applicable. We keep ite to reduce complexity.
    NOTE: Additional simplification will be handled via the implementation of by_cases in Blaster.
-/

-- ∀ (c p q : Prop) (f : c → Prop → Prop), [Decidable c] →
--   if h : c then f h p else q ===>
-- ∀ (c p q : Prop) (f : c → Prop → Prop),
--   Blaster.dite' c (λ h : _ => f h p) (λ _ => q)
#testOptimize [ "DIteToPropExpr_1", proof ]
  ∀ (c p q : Prop) (f : c → Prop → Prop), [Decidable c] →
    if h : c then f h p else q ===>
  ∀ (c p q : Prop) (f : c → Prop → Prop),
    Blaster.dite' c (λ h : _ => f h p) (λ _ => q)

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   if h : c then True else f h p ===>
-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop) (h : ¬ c), f h p
#testOptimize [ "DIteToPropExpr_2", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    if h : c then True else f h p ===>
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop) (h : ¬ c), f h p

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   if h : c then f h p else True ===>
-- ∀ (c p : Prop) (f : c → Prop → Prop) (h : c), f h p
#testOptimize [ "DIteToPropExpr_3", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    if h : c then f h p else True ===>
  ∀ (c p : Prop) (f : c → Prop → Prop) (h : c), f h p


-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   if h : c then False else f h p ===>
-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), ¬ c ∧ ∀ (h : ¬ c), f h p
#testOptimize [ "DIteToPropExpr_4", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    if h : c then False else f h p ===>
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), ¬ c ∧ ∀ (h : ¬ c), f h p

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   if h : c then f h p else False ===>
-- ∀ (c p : Prop) (f : c → Prop → Prop), c ∧ ∀ (h : c), f h p
#testOptimize [ "DIteToPropExpr_5", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    if h : c then f h p else False ===>
  ∀ (c p : Prop) (f : c → Prop → Prop), c ∧ ∀ (h : c), f h p

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--  if h : c then c else f h p ===>
-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop) (h : ¬ c), f h p
#testOptimize [ "DIteToPropExpr_6", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
   if h : c then c else f h p ===>
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop) (h : ¬ c), f h p

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   if h : c then f h p else c ===>
-- ∀ (c p : Prop) (f : c → Prop → Prop), c ∧ ∀ (h : c), f h p
#testOptimize [ "DIteToPropExpr_7", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    if h : c then f h p else c ===>
  ∀ (c p : Prop) (f : c → Prop → Prop), c ∧ ∀ (h : c), f h p

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   if h : c then ¬ c else f h p ===>
-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), ¬ c ∧ ∀ (h : ¬ c), f h p
#testOptimize [ "DIteToPropExpr_8", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    if h : c then ¬ c else f h p ===>
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), ¬ c ∧ ∀ (h : ¬ c), f h p

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   if h : c then f h p else ¬ c ===>
-- ∀ (c p : Prop) (f : c → Prop → Prop) (h : c), f h p
#testOptimize [ "DIteToPropExpr_9", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    if h : c then f h p else ¬ c ===>
  ∀ (c p : Prop) (f : c → Prop → Prop) (h : c), f h p

-- ∀ (c p q : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   if h : ¬ c then f h p else q ===>
-- ∀ (c p q : Prop) (f : ¬ c → Prop → Prop),
--  Blaster.dite' c (λ _ => q) (λ h : _ => f h p)
#testOptimize [ "DIteToPropExpr_10", proof ]
  ∀ (c p q : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    if h : ¬ c then f h p else q ===>
  ∀ (c p q : Prop) (f : ¬ c → Prop → Prop),
    Blaster.dite' c (λ _ => q) (λ h : _ => f h p)

-- ∀ (c : Bool) (p q : Prop) (f : c → Prop → Prop),
--   if h : c then f h p else q ===>
-- ∀ (c : Bool) (p q : Prop) (f : true = c → Prop → Prop),
--  Blaster.dite' (true = c) (λ h : _ => f h p) (λ _ => q)
#testOptimize [ "DIteToPropExpr_11", proof ]
  ∀ (c : Bool) (p q : Prop) (f : c → Prop → Prop),
    if h : c then f h p else q ===>
  ∀ (c : Bool) (p q : Prop) (f : true = c → Prop → Prop),
    Blaster.dite' (true = c) (λ h : _ => f h p) (λ _ => q)

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--   if h : c then True else f h p ===>
-- ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop) (h : false = c), f h p
#testOptimize [ "DIteToPropExpr_12", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
    if h : c then True else f h p ===>
  ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop) (h : false = c), f h p

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--   if h : c then f h p else True ===>
-- ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop) (h : true = c), f h p
#testOptimize [ "DIteToPropExpr_13", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
    if h : c then f h p else True ===>
  ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop) (h : true = c), f h p

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--   if h : c then False else f h p ===>
-- ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop),
--   false = c ∧ ∀ (h : false = c), f h p
#testOptimize [ "DIteToPropExpr_14", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
    if h : c then False else f h p ===>
  ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop),
    false = c ∧ ∀ (h : false = c), f h p

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--   if h : c then f h p else False ===>
-- ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop),
--   true = c ∧ ∀ (h : true = c), f h p
#testOptimize [ "DIteToPropExpr_15", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
    if h : c then f h p else False ===>
  ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop),
    true = c ∧ ∀ (h : true = c), f h p

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--   if h : c then c else f h p ===>
-- ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop)
--   (h : false = c), f h p
#testOptimize [ "DIteToPropExpr_16", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
    if h : c then c else f h p ===>
  ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop)
    (h : false = c), f h p

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--   if h : c then f h p else c ===>
-- ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop),
--   true = c ∧ ∀ (h : true = c), f h p
#testOptimize [ "DIteToPropExpr_17", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
    if h : c then f h p else c ===>
  ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop),
    true = c ∧ ∀ (h : true = c), f h p

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--   if h : c then !c else f h p ===>
-- ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop),
--    false = c ∧ ∀ (h : false = c), f h p
#testOptimize [ "DIteToPropExpr_18", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
    if h : c then !c else f h p ===>
  ∀ (c : Bool) (p : Prop) (f : false = c → Prop → Prop),
     false = c ∧ ∀ (h : false = c), f h p

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--   if h : c then f h p else !c ===>
-- ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop)
--   (h : true = c), f h p
#testOptimize [ "DIteToPropExpr_19", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
    if h : c then f h p else !c ===>
  ∀ (c : Bool) (p : Prop) (f : true = c → Prop → Prop)
    (h : true = c), f h p

-- ∀ (c : Bool) (p q : Prop) (f : !c → Prop → Prop),
--   if h : !c then f h p else q ===>
-- ∀ (c : Bool) (p q : Prop) (f : false = c → Prop → Prop),
--   Blaster.dite' (true = c) (λ _ => q) (λ h : _ => f (Blaster.false_eq_of_not_true_eq h) p)
#testOptimize [ "DIteToPropExpr_20", proof ]
  ∀ (c : Bool) (p q : Prop) (f : !c → Prop → Prop),
    if h : !c then f h p else q ===>
  ∀ (c : Bool) (p q : Prop) (f : false = c → Prop → Prop),
    Blaster.dite' (true = c) (λ _ => q) (λ h : _ => f (Blaster.false_eq_of_not_true_eq h) p)

-- ∀ (c p q : Prop) (f : c → Prop → Prop), [Decidable c] →
--   (if h : c then f h p else q) → ((¬ c → q) ∧ ∀ (h : c), f h p) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_21", proof ]
  ∀ (c p q : Prop) (f : c → Prop → Prop), [Decidable c] →
    (if h : c then f h p else q) → ((¬ c → q) ∧ ∀ (h : c), f h p) ===> True

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   (if h : c then True else f h p) = ∀ (h : ¬ c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_22", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    (if h : c then True else f h p) = ∀ (h : ¬ c), f h p ===> True

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   (if h : c then f h p else True) = ∀ (h : c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_23", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    (if h : c then f h p else True) = ∀ (h : c), f h p ===> True

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   (if h : c then False else f h p) = ((c → False) ∧ ∀ (h : ¬ c), f h p) ===> True
#testOptimize [ "DIteToPropExpr_24", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    (if h : c then False else f h p) = ((c → False) ∧ ∀ (h : ¬ c), f h p) ===> True

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   (if h : c then f h p else False) = ((∀ (h : c), f h p) ∧ (¬ c → False)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_25", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    (if h : c then f h p else False) = ((∀ (h : c), f h p) ∧ (¬ c → False)) ===> True

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   (if h : c then c else f h p) = ∀ (h : ¬ c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_26", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    (if h : c then c else f h p) = ∀ (h : ¬ c), f h p ===> True

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   (if h : c then f h p else c) = (c ∧ ∀ (h : c), f h p) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_27", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    (if h : c then f h p else c) = (c ∧ ∀ (h : c), f h p) ===> True

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   (if h : c then ¬ c else f h p) = ((∀ (h : ¬ c), f h p) ∧ ¬ c) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_28", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    (if h : c then ¬ c else f h p) = ((∀ (h : ¬ c), f h p) ∧ ¬ c) ===> True

-- ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
--   (if h : c then f h p else ¬ c) = ∀ (h : c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_29", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop), [Decidable c] →
    (if h : c then f h p else ¬ c) = ∀ (h : c), f h p ===> True

-- ∀ (c p q : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
--   (if h : ¬ c then f h p else q) → ((∀ (h :¬ c), f h p) ∧ (c → q)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_30", proof ]
  ∀ (c p q : Prop) (f : ¬ c → Prop → Prop), [Decidable c] →
    (if h : ¬ c then f h p else q) → ((∀ (h :¬ c), f h p) ∧ (c → q)) ===> True

-- ∀ (c : Bool) (p q : Prop) (f : c → Prop → Prop),
--   (if h : c then f h p else q) → ((∀ (h : c), f h p) ∧ (false = c → q)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_31", proof ]
  ∀ (c : Bool) (p q : Prop) (f : c → Prop → Prop),
    (if h : c then f h p else q) → ((∀ (h : c), f h p) ∧ (false = c → q)) ===> True

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--   (if h : c then True else f h p) = ∀ (h : ¬ c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_32", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
    (if h : c then True else f h p) = ∀ (h : ¬ c), f h p ===> True

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--   (if h : c then f h p else True) = ∀ (h : c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_33", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
    (if h : c then f h p else True) = ∀ (h : c), f h p ===> True

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--    (if h : c then False else f h p) = ((∀ (h : ¬ c), f h p) ∧ (true = c → False)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_34", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
     (if h : c then False else f h p) = ((∀ (h : ¬ c), f h p) ∧ (true = c → False)) ===> True

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--    (if h : c then f h p else False) = ((false = c → False) ∧ ∀ (h : c), f h p) ===> True
#testOptimize [ "DIteToPropExpr_35", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
     (if h : c then f h p else False) = ((false = c → False) ∧ ∀ (h : c), f h p) ===> True

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--   (if h : c then true = c else f h p) = ∀ (h : ¬ c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_36", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
    (if h : c then true = c else f h p) = ∀ (h : ¬ c), f h p ===> True

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--   (if h : c then f h p else c) = ((∀ (h : c), f h p) ∧ (true = c)) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_37", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
    (if h : c then f h p else c) = ((∀ (h : c), f h p) ∧ (true = c)) ===> True

-- ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
--   (if h : c then true = !c else f h p) =
--   ((false = c) ∧ ∀ (h : ¬ c), f h p) ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_38", proof ]
  ∀ (c : Bool) (p : Prop) (f : ¬ c → Prop → Prop),
    (if h : c then true = !c else f h p) =
    ((false = c) ∧ ∀ (h : ¬ c), f h p) ===> True

-- ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
--      (if h : c then f h p else true = !c) = ∀ (h : c), f h p ===> True
-- Test case to validate expression caching after rewriting
#testOptimize [ "DIteToPropExpr_39", proof ]
  ∀ (c : Bool) (p : Prop) (f : c → Prop → Prop),
       (if h : c then f h p else true = !c) = ∀ (h : c), f h p ===> True

-- ∀ (c : Prop) (p q : Prop) (f : ¬ c → Prop → Prop) [Decidable c],
--   (if h : ¬ c then f h p else q) → ((true = c → q) ∧ ∀ (h : ¬ c), f h p) ===> True
#testOptimize [ "DIteToPropExpr_40", proof ]
  ∀ (c : Prop) (p q : Prop) (f : ¬ c → Prop → Prop) [Decidable c],
    (if h : ¬ c then f h p else q) → ((true = c → q) ∧ ∀ (h : ¬ c), f h p) ===> True

-- ∀ (c : Prop) (p q : Prop) (f : c → Prop → Prop) (g : ¬ c → Prop → Prop) [Decidable c],
--   (if h : c then f h p else g h q) → (∀ (h : c), f h p) ∧ (∀ (h : ¬ c), g h q) ===> True
#testOptimize [ "DIteToPropExpr_41", proof ]
  ∀ (c : Prop) (p q : Prop) (f : c → Prop → Prop) (g : ¬ c → Prop → Prop) [Decidable c],
    (if h : c then f h p else g h q) → (∀ (h : c), f h p) ∧ (∀ (h : ¬ c), g h q) ===> True

-- ∀ (c : Prop) [Decidable c], (if h : c then True else False) ===>
-- ∀ (c : Prop), c
#testOptimize [ "DIteToPropExpr_42", proof ]
  ∀ (c : Prop) [Decidable c], (if _h : c then True else False) ===>
  ∀ (c : Prop), c

-- ∀ (c : Prop) [Decidable c], (if h : c then False else True) ===>
-- ∀ (c : Prop), ¬ c
#testOptimize [ "DIteToPropExpr_43", proof ]
  ∀ (c : Prop) [Decidable c], (if _h : c then False else True) ===>
  ∀ (c : Prop), ¬ c

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop) [Decidable c], (if h : c then c else f h p) ===>
-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop) (h : ¬ c), f h p
#testOptimize [ "DIteToPropExpr_44", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop) [Decidable c], (if h : c then c else f h p) ===>
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop) (h : ¬ c), f h p

-- ∀ (c p : Prop) (f : c → Prop → Prop) [Decidable c], (if h : c then f h p else c) ===>
-- ∀ (c p : Prop) (f : c → Prop → Prop), c ∧ (∀ (h : c), f h p)
#testOptimize [ "DIteToPropExpr_45", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop) [Decidable c], (if h : c then f h p else c) ===>
  ∀ (c p : Prop) (f : c → Prop → Prop), c ∧ (∀ (h : c), f h p)

-- ∀ (c p : Prop) (f : c → Prop → Prop) [Decidable c], (if h : c then f h p else ¬ c) ===>
-- ∀ (c p : Prop) (f : c → Prop → Prop) (h : c), f h p
#testOptimize [ "DIteToPropExpr_46", proof ]
  ∀ (c p : Prop) (f : c → Prop → Prop) [Decidable c], (if h : c then f h p else ¬ c) ===>
  ∀ (c p : Prop) (f : c → Prop → Prop) (h : c), f h p

-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop) [Decidable c], (if h : c then ¬ c else f h p) ===>
-- ∀ (c p : Prop) (f : ¬ c → Prop → Prop), ¬ c ∧ ∀ (h : ¬ c), f h p
#testOptimize [ "DIteToPropExpr_47", proof ]
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop) [Decidable c], (if h : c then ¬ c else f h p) ===>
  ∀ (c p : Prop) (f : ¬ c → Prop → Prop), ¬ c ∧ ∀ (h : ¬ c), f h p

-- ∀ (c d : Bool) (a b : Prop) (g : ¬ (true = c) → Prop)
--   (f : (if h : ¬ (true = c) then g h else b) → ¬ (true = d) → Prop → Prop),
--   (∀ (h1 : if h : ¬ (true = c) then g h else b) (h2 : ¬ (true = d)), (f h1 h2 a ∨ True)) ∧ a
-- ===> ∀ (a : Prop), a
-- Test case to validate a function binder whose proof domains are rewritten in two passes
#testOptimize [ "DIteToPropExpr_48", proof ]
  ∀ (c d : Bool) (a b : Prop) (g : ¬ (true = c) → Prop)
    (f : (if h : ¬ (true = c) then g h else b) → ¬ (true = d) → Prop → Prop),
    (∀ (h1 : if h : ¬ (true = c) then g h else b) (h2 : ¬ (true = d)), (f h1 h2 a ∨ True)) ∧ a
  ===> ∀ (a : Prop), a


/-! Test cases to ensure that simplification rule
      `dite c (fun h : c => e1) (fun h : ¬ c => e2)` ==> (c → e1) ∧ (¬ c → e2) (if Type(e1) = Prop)`
    is not applied wrongly.
 -/

-- ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat), [Decidable c] →
--   (if h : c then f h x else y) < z ===>
-- ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat),
--   Blaster.dite' c (fun h : _ => f h x) (fun _ => y) < z
#testOptimize [ "DIteToPropExprUnchanged_1", proof ]
  ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat), [Decidable c] →
    (if h : c then f h x else y) < z ===>
  ∀ (c : Prop) (x y z : Nat) (f : c → Nat → Nat),
    Blaster.dite' c (fun h : _ => f h x) (fun _ => y) < z

-- ∀ (c : Bool) (x y z : Nat) (f : c → Nat → Nat),
--   (if h : c then f h x else y) < z ===>
-- ∀ (c : Bool) (x y z : Nat) (f : true = c → Nat → Nat),
--  Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y) < z
#testOptimize [ "DIteToPropExprUnchanged_2", proof ]
  ∀ (c : Bool) (x y z : Nat) (f : c → Nat → Nat), (if h : c then f h x else y) < z ===>
  ∀ (c : Bool) (x y z : Nat) (f : true = c → Nat → Nat),
    Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y) < z


-- ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat), [Decidable c] →
--   (if h : ¬ c then f h x else y) < z ===>
-- ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat),
--   Blaster.dite' c (fun _ => y) (fun h : _ => f h x) < z
#testOptimize [ "DIteToPropExprUnchanged_3", proof ]
  ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat), [Decidable c] →
    (if h : ¬ c then f h x else y) < z ===>
  ∀ (c : Prop) (x y z : Nat) (f : ¬ c → Nat → Nat),
    Blaster.dite' c (fun _ => y) (fun h : _ => f h x) < z

-- ∀ (c : Bool) (x y z : Nat) (f : !c → Nat → Nat),
--   (if h : !c then f h x else y) < z
--  ∀ (c : Bool) (x y z : Nat) (f : false = c → Nat → Nat),
--   Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x) < z
#testOptimize [ "DIteToPropExprUnchanged_4", proof ]
  ∀ (c : Bool) (x y z : Nat) (f : !c → Nat → Nat), (if h : !c then f h x else y) < z ===>
  ∀ (c : Bool) (x y z : Nat) (f : false = c → Nat → Nat),
    Blaster.dite' (true = c) (fun _ => y) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x) < z

--  ∀ (c : Bool) (x y : Int) (f : ¬ c → Int → Int),
--   (if h : c then -x else f h x) > y ===>
-- ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
--   y < Blaster.dite' (true = c) (fun _ => x.neg) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)
#testOptimize [ "DIteToPropExprUnchanged_5", proof ]
  ∀ (c : Bool) (x y : Int) (f : ¬ c → Int → Int), (if h : c then -x else f h x) > y ===>
  ∀ (c : Bool) (x y : Int) (f : false = c → Int → Int),
  y < Blaster.dite' (true = c) (fun _ => x.neg) (fun h : _ => f (Blaster.false_eq_of_not_true_eq h) x)

-- ∀ (c : Bool) (x y : Int) (f : c → Int → Int),
--    let p := x + y; let q := x - y;
--    (if h : c then f h p else q) > x ===>
-- ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
--    x < Blaster.dite' (true = c) (fun h : _ => f h (x.add y)) (fun _ => x.add y.neg)
#testOptimize [ "DIteToPropExprUnchanged_6", proof ]
  ∀ (c : Bool) (x y : Int) (f : c → Int → Int),
     let p := x + y; let q := x - y;
     (if h : c then f h p else q) > x ===>
  ∀ (c : Bool) (x y : Int) (f : true = c → Int → Int),
    x < Blaster.dite' (true = c) (fun h : _ => f h (x.add y)) (fun _ => x.add y.neg)

-- ∀ (a b : Bool) (x y : Int) (f : (! a) || b → Int → Int),
--  (if h : (! a) || b then f h x else y) > x ===>
-- ∀ (a b : Bool) (x y : Int) (f : true = (b || !a) → Int → Int),
--   x < Blaster.dite' (true = (b || !a)) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteToPropExprUnchanged_7", proof ]
  ∀ (a b : Bool) (x y : Int) (f : (! a) || b → Int → Int),
     (if h : (! a) || b then f h x else y) > x ===>
  ∀ (a b : Bool) (x y : Int) (f : true = (b || !a) → Int → Int),
    x < Blaster.dite' (true = (b || !a)) (fun h : _ => f h x) (fun _ => y)

-- ∀ (a b : Prop) (x y : Int) (f : ¬ a ∨ b → Int → Int), [Decidable a] → [Decidable b] →
--   (if h : ¬ a ∨ b then f h x else y) > x ===>
-- ∀ (a b : Prop) (x y : Int) (f : b ∨ ¬ a → Int → Int),
--   x < Blaster.dite' (b ∨ ¬ a) (fun h : _=> f h x) (fun _ => y)
#testOptimize [ "DIteToPropExprUnchanged_8", proof ]
  ∀ (a b : Prop) (x y : Int) (f : ¬ a ∨ b → Int → Int), [Decidable a] → [Decidable b] →
    (if h : ¬ a ∨ b then f h x else y) > x ===>
  ∀ (a b : Prop) (x y : Int) (f : b ∨ ¬ a → Int → Int),
    x < Blaster.dite' (b ∨ ¬ a) (fun h : _=> f h x) (fun _ => y)

-- ∀ (a : Prop) (c b : Bool) (f : c → Prop → Prop), [Decidable a] →
--  (if h : c then f h a else b) = (if h : c then f h a else b) ===> True
#testOptimize [ "DIteToPropExprUnchanged_9", proof ]
  ∀ (a : Prop) (c b : Bool) (f : c → Prop → Prop), [Decidable a] →
   (if h : c then f h a else b) = (if h : c then f h a else b) ===> True

-- ∀ (c d : Bool) (x y : Int) (f : ¬ (true = c) → ¬ (true = d) → Int),
--   (if h1 : true = c then x else if h2 : true = d then x else f h1 h2) = y ===>
-- ∀ (c d : Bool) (x y : Int) (f : false = c → false = d → Int),
--   y = Blaster.dite' (true = c) (fun _ => x) (fun h1 : _ => Blaster.dite' (true = d) (fun _ => x)
--     (fun h2 : _ => f (Blaster.false_eq_of_not_true_eq h1) (Blaster.false_eq_of_not_true_eq h2)))
#testOptimize [ "DIteToPropExprUnchanged_10", proof ]
  ∀ (c d : Bool) (x y : Int) (f : ¬ (true = c) → ¬ (true = d) → Int),
    (if h1 : true = c then x else if h2 : true = d then x else f h1 h2) = y ===>
  ∀ (c d : Bool) (x y : Int) (f : false = c → false = d → Int),
    y = Blaster.dite' (true = c) (fun _ => x) (fun h1 : _ => Blaster.dite' (true = d) (fun _ => x)
      (fun h2 : _ => f (Blaster.false_eq_of_not_true_eq h1) (Blaster.false_eq_of_not_true_eq h2)))

-- ∀ (c d : Bool) (x y : Int) (f : true = c → ¬ (true = d) → Int),
--   (if h1 : true = c then (if h2 : true = d then x else f h1 h2) else x) = y ===>
-- ∀ (c d : Bool) (x y : Int) (f : true = c → false = d → Int),
--   y = Blaster.dite' (true = c) (fun h1 : _ => Blaster.dite' (true = d) (fun _ => x)
--     (fun h2 : _ => f h1 (Blaster.false_eq_of_not_true_eq h2))) (fun _ => x)
#testOptimize [ "DIteToPropExprUnchanged_11", proof ]
  ∀ (c d : Bool) (x y : Int) (f : true = c → ¬ (true = d) → Int),
    (if h1 : true = c then (if h2 : true = d then x else f h1 h2) else x) = y ===>
  ∀ (c d : Bool) (x y : Int) (f : true = c → false = d → Int),
    y = Blaster.dite' (true = c) (fun h1 : _ => Blaster.dite' (true = d) (fun _ => x)
      (fun h2 : _ => f h1 (Blaster.false_eq_of_not_true_eq h2))) (fun _ => x)

-- ∀ (c : Bool) (x y : Nat) (f : c → Nat → Nat),
--   (if h : c then f h x else y) > x ===>
-- ∀ (c : Bool) (x y : Nat) (f : true = c → Nat → Nat),
--  x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)
#testOptimize [ "DIteToBoolExprUnchanged_10", proof ]
  ∀ (c : Bool) (x y : Nat) (f : c → Nat → Nat),
    (if h : c then f h x else y) > x ===>
  ∀ (c : Bool) (x y : Nat) (f : true = c → Nat → Nat),
    x < Blaster.dite' (true = c) (fun h : _ => f h x) (fun _ => y)

/-! Test cases for the simplification rule
  `dite a (fun h1 : a => dite c (fun h2 : c => e1) (fun _ => e2)) (fun _ => dite c (fun h2 : c => e1) (fun _ => e3))` ==>
  `dite c (fun h2 : c => e1) (fun _ => dite a (fun h1 : a => e2) (fun _ => e3))`

-/

-- ∀ (a c : Prop) [Decidable a] [Decidable c] (x y w : Nat) (f : ¬ a → Nat → Nat) (g : c → Nat → Nat),
--     (if h1 : a then (if  h2 : c then g h2 x else y) else (if h2 : c then g h2 x else f h1 w)) =
--     (if h2 : c then g h2 x else (if h1 : a then y else f h1 w)) ===> True
#testOptimize [ "DIteFactorizeThen_1", proof ]
  ∀ (a c : Prop) [Decidable a] [Decidable c] (x y w : Nat) (f : ¬ a → Nat → Nat) (g : c → Nat → Nat),
    (if h1 : a then (if  h2 : c then g h2 x else y) else (if h2 : c then g h2 x else f h1 w)) =
    (if h2 : c then g h2 x else (if h1 : a then y else f h1 w)) ===> True

-- ∀ (a c : Bool) (x y w : Nat) (f : ¬ a → Nat → Nat) (g : c → Nat → Nat),
--     (if h1 : a then (if  h2 : c then g h2 x else y) else (if h2 : c then g h2 x else f h 1 w)) =
--     (if h2 : c then g h2 x else (if h1 : a then y else f h1 w)) ===> True
#testOptimize [ "DIteFactorizeThen_2", proof ]
  ∀ (a c : Bool) (x y w : Nat) (f : ¬ a → Nat → Nat) (g : c → Nat → Nat),
    (if h1 : a then (if h2 : c then g h2 x else y) else (if h2 : c then g h2 x else f h1 w)) =
    (if h2 : c then g h2 x else (if h1 : a then y else f h1 w)) ===> True

#testOptimize [ "DIteFactorizeThen_3", proof ]
  ∀ (a c : Prop) [Decidable a] [Decidable c] (t' : c → Nat)
      (f : a → ¬ c → Nat) (g : ¬ a → ¬ c → Nat),
    (if h1 : a then (if h2 : c then t' h2 else f h1 h2)
                 else (if h2 : c then t' h2 else g h1 h2)) =
    (if h2 : c then t' h2 else (if h1 : a then f h1 h2 else g h1 h2)) ===> True

/-! Test cases for the simplification rule
  `dite a (fun h1 : a => dite c (fun _ => e1) (fun h2 : ¬ c => e2)) (fun _ => dite c (fun _ => e3) (fun h2 : ¬ c => e2))` ==>
  `dite c (fun _ => dite a (fun h1 : a => e1) (fun _ => e3)) (fun h2 : ¬ c => e2)`
-/

-- ∀ (a c : Prop) [Decidable a] [Decidable c] (x y w : Nat) (f : a → Nat → Nat) (g : ¬ c → Nat → Nat),
--   (if h1 : a then (if h2 : c then f h1 x else g h2 y) else (if h2 : c then w else g h2 y)) =
--   (if h2 : c then (if h1 : a then f h1 x else w) else g h2 y) ===> True
#testOptimize [ "DIteFactorizeElse_1", proof ]
  ∀ (a c : Prop) [Decidable a] [Decidable c] (x y w : Nat) (f : a → Nat → Nat) (g : ¬ c → Nat → Nat),
    (if h1 : a then (if h2 : c then f h1 x else g h2 y) else (if h2 : c then w else g h2 y)) =
    (if h2 : c then (if h1 : a then f h1 x else w) else g h2 y) ===> True

/-! Test cases for simplfication rule
  `dite c (fun h : c => e1) (fun h : _ => e2) x₁ … xₙ ==> e1 x₁ … xₙ (if c := _ ∈ hypothesisContext.hypothesisMap ∧ ¬ e1.hasLooseBVars)`
-/

-- ∀ (c : Prop) [Decidable c] (x y : Nat), c → (if _h : c then x else y) = x ===> True
#testOptimize [ "DiteReduceHypThen_1", proof ]
  ∀ (c : Prop) [Decidable c] (x y : Nat), c → (if _h : c then x else y) = x ===> True

/-! Test cases for simplification rule
  `dite c (fun h : c => e1) (fun h : ¬ c => e2) x₁ … xₙ ==> e1[h/h'] x₁ … xₙ (if c := h' ∈ hypothesisContext.hypothesisMap ∧ e1.hasLooseBVars)`
-/

-- ∀ (c : Prop) [Decidable c] (f : c → Nat) (y : Nat) (h : c),
--   (if h' : c then f h' else y) = f h ===> True
#testOptimize [ "DiteReduceHypThenLooseBvars_1", proof ]
  ∀ (c : Prop) [Decidable c] (f : c → Nat) (y : Nat) (h : c),
    (if h' : c then f h' else y) = f h ===> True

/-! Test cases for simplification rule
  `dite c (fun h : _ => e1) (fun h : ¬ c => e2) x₁ … xₙ ==> e2 x₁ … xₙ (if ∃ e := _ ∈ hypothesisContext.hypothesisMap ∧ ¬ e2.hasLooseBVars ∧ e = optimizeAdvancedNot (¬ c))`
-/

-- ∀ (c : Prop) [Decidable c] (x y : Nat), ¬ c → (if _h : c then x else y) = y ===> True
#testOptimize [ "DiteReduceHypElse_1", proof ]
  ∀ (c : Prop) [Decidable c] (x y : Nat), ¬ c → (if _h : c then x else y) = y ===> True

-- `¬ (true = b)` is normalized to `false = b`, the hypothesis
-- ∀ (b : Bool) (x y : Nat), false = b → (if _h : true = b then x else y) = y ===> True
#testOptimize [ "DiteReduceHypElse_2", proof ]
  ∀ (b : Bool) (x y : Nat), false = b → (if _h : true = b then x else y) = y ===> True

-- `¬ ¬ c` is normalized to `c`, the hypothesis
-- ∀ (c : Prop) [Decidable c] (x y : Nat), c → (if _h : ¬ c then x else y) = y ===> True
#testOptimize [ "DiteReduceHypElse_3", proof ]
  ∀ (c : Prop) [Decidable c] (x y : Nat), c → (if _h : ¬ c then x else y) = y ===> True

-- `¬ (¬ a ∧ ¬ b)` is normalized to `a ∨ b`, the hypothesis
-- ∀ (a b : Prop) [Decidable a] [Decidable b] (x y : Nat), a ∨ b → (if _h : ¬ a ∧ ¬ b then x else y) = y ===> True
#testOptimize [ "DiteReduceHypElse_4", proof ]
  ∀ (a b : Prop) [Decidable a] [Decidable b] (x y : Nat), a ∨ b → (if _h : ¬ a ∧ ¬ b then x else y) = y ===> True

-- `¬ (false = b)` is normalized to `true = b`, the hypothesis
-- ∀ (b : Bool) (x y : Nat), true = b → (if _h : false = b then x else y) = y ===> True
#testOptimize [ "DiteReduceHypElse_5", proof ]
  ∀ (b : Bool) (x y : Nat), true = b → (if _h : false = b then x else y) = y ===> True

/-! Test cases for simplification rule
  `dite c (fun h : c => e1) (fun h : ¬ c => e2) x₁ … xₙ ==> e2[h/h'] x₁ … xₙ (if ∃ e := h' ∈ hypothesisContext.hypothesisMap ∧ e2.hasLooseBVars ∧ e = optimizeAdvancedNot (¬ c))`
-/

-- ∀ (c : Prop) [Decidable c] (f : ¬ c → Nat) (x : Nat) (h : ¬ c),
--   (if h' : c then x else f h') = f h ===> True
#testOptimize [ "DiteReduceHypElseLooseBvars_1", proof ]
  ∀ (c : Prop) [Decidable c] (f : ¬ c → Nat) (x : Nat) (h : ¬ c),
    (if h' : c then x else f h') = f h ===> True

-- `¬ (true = b)` is normalized to `false = b`, the hypothesis, and the else branch uses the proof of `¬ (true = b)`
-- ∀ (b : Bool) (f : ¬ (true = b) → Nat) (x : Nat) (h : ¬ (true = b)),
--   (if h' : true = b then x else f h') = f h ===> True
#testOptimize [ "DiteReduceHypElseLooseBvars_2", proof ]
  ∀ (b : Bool) (f : ¬ (true = b) → Nat) (x : Nat) (h : ¬ (true = b)),
    (if h' : true = b then x else f h') = f h ===> True

-- ∀ (a c : Bool) (x y w : Nat) (f : a → Nat → Nat) (g : ¬ c → Nat → Nat),
--   (if h1 : a then (if h2 : c then f h1 x else g h2 y) else (if h2 : c then w else g h2 y)) =
--   (if h2 : c then (if h1 : a then f h1 x else w) else g h2 y) ===> True
#testOptimize [ "DIteFactorizeElse_2", proof ]
  ∀ (a c : Bool) (x y w : Nat) (f : a → Nat → Nat) (g : ¬ c → Nat → Nat),
    (if h1 : a then (if h2 : c then f h1 x else g h2 y) else (if h2 : c then w else g h2 y)) =
    (if h2 : c then (if h1 : a then f h1 x else w) else g h2 y) ===> True

#testOptimize [ "DIteFactorizeElse_3", proof ]
  ∀ (a c : Prop) [Decidable a] [Decidable c] (e' : ¬ c → Nat)
      (f : a → c → Nat) (g : ¬ a → c → Nat),
    (if h1 : a then (if h2 : c then f h1 h2 else e' h2)
                 else (if h2 : c then g h1 h2 else e' h2)) =
    (if h2 : c then (if h1 : a then f h1 h2 else g h1 h2) else e' h2) ===> True

/-! Test cases for ensure that the factorization rules are not applied wrongly -/

def dIteFactorizeUnchanged_1 : Expr :=
Lean.Expr.forallE `a
  (Lean.Expr.sort (Lean.Level.zero))
  (Lean.Expr.forallE `c
    (Lean.Expr.sort (Lean.Level.zero))
    (Lean.Expr.forallE `x
      (Lean.Expr.const `Nat [])
      (Lean.Expr.forallE `y
        (Lean.Expr.const `Nat [])
        (Lean.Expr.forallE `w
          (Lean.Expr.const `Nat [])
          (Lean.Expr.app
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app (Lean.Expr.const `LT.lt [Lean.Level.zero]) (Lean.Expr.const `Nat []))
                (Lean.Expr.const `instLTNat []))
              (Lean.Expr.lit (Lean.Literal.natVal 0)))
            (Lean.Expr.app
              (Lean.Expr.app
                (Lean.Expr.app
                  (Lean.Expr.app
                    (Lean.Expr.const `Blaster.dite' [Lean.Level.succ (Lean.Level.zero)])
                    (Lean.Expr.const `Nat []))
                  (Lean.Expr.bvar 4))
                (Lean.Expr.lam
                  `h1
                  (Lean.Expr.bvar 4)
                  (Lean.Expr.app
                    (Lean.Expr.app
                      (Lean.Expr.app
                        (Lean.Expr.app
                          (Lean.Expr.const `Blaster.dite' [Lean.Level.succ (Lean.Level.zero)])
                          (Lean.Expr.const `Nat []))
                        (Lean.Expr.bvar 4))
                      (Lean.Expr.lam `h2 (Lean.Expr.bvar 4) (Lean.Expr.bvar 4) (Lean.BinderInfo.default)))
                    (Lean.Expr.lam
                      `h2
                      (Lean.Expr.app (Lean.Expr.const `Not []) (Lean.Expr.bvar 4))
                      (Lean.Expr.bvar 3)
                      (Lean.BinderInfo.default)))
                  (Lean.BinderInfo.default)))
              (Lean.Expr.lam
                `h1
                (Lean.Expr.app (Lean.Expr.const `Not []) (Lean.Expr.bvar 4))
                (Lean.Expr.bvar 1)
                (Lean.BinderInfo.default))))
          (Lean.BinderInfo.default))
        (Lean.BinderInfo.default))
      (Lean.BinderInfo.default))
    (Lean.BinderInfo.default))
  (Lean.BinderInfo.default)
elab "dIteFactorizeUnchanged_1" : term => return dIteFactorizeUnchanged_1

#testOptimize [ "DIteFactorizeUnchanged_1", proof ]
  ∀ (a c : Prop) [Decidable a] [Decidable c] (x y w : Nat),
    (if _ : a then (if _ : c then x else y) else w) > 0 ===> dIteFactorizeUnchanged_1


end Test.OptimizeDITE
