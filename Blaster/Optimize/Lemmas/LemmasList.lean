import Lean

namespace Blaster

universe u

/-! ## Lemma to validate the simplification rule `List.length (e₁ :: ... :: eₙ :: x ) ===> n + List.length x`
-/

protected theorem list_length_take_drop {α : Type u} (n : Nat) (l : List α) :
    l.length = (l.take n).length + (l.drop n).length := by
  rw [← List.length_append, List.take_append_drop]

end Blaster
