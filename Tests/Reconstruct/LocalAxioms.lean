import Blaster

-- a reconstruction gap is a warning, so it fails the build
set_option warningAsError true

/-! ## Local `Prop` axioms
    NOTE: `Translate.main` adds them as head binders to every later goal of the module. -/

opaque localPP : Nat → Nat → Nat → Prop

-- an axiom reduced to `True` and dropped before being opened, and an axiom kept
axiom localTrueAxiom : ∀ (n : Nat), n ≥ 0
axiom localKeptAxiom : ∀ (n : Nat), localPP n n n
example : ∀ (a b : Prop), a → (a ∧ b) = b := by blaster
example : (∀ (a b : Prop), a → True → b) = ∀ (a b : Prop), a → a → (a ∧ b) := by blaster

-- an axiom of a class type, opened as a local instance, with instances of another type resolved
structure LocalFoo where n : Nat
instance : BEq LocalFoo := ⟨fun a b => a.n == b.n⟩
structure LocalBar where n : Nat
instance : BEq LocalBar := ⟨fun a b => a.n == b.n⟩
axiom localLawfulAxiom : LawfulBEq LocalFoo
example (b : LocalBar) : (b == b) = true := by blaster
