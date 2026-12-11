import Lean
import Blaster.Optimize.Decidable
import Blaster.Optimize.Lemmas.LemmasITE

namespace Blaster

universe u

/-! ## Lemma to validate the simplfication rule `List.get?Internal (e₀ :: … :: eₖ :: x) N ==> some e_N (if N ≤ k)`-/
noncomputable def listGetUnfold {α : Type u} (i : Nat) : Nat → List α → List α → Option α
  | n, [],      x => x.get?Internal (i - n)
  | n, a :: as, x => @Blaster.dite' (Option α) (n = i) (fun _ => some a) (fun _ => listGetUnfold i (n + 1) as x)

protected theorem list_get?_unfold_aux {α : Type u} (l x : List α) (i : Nat) :
    ∀ n, n ≤ i → (l ++ x).get?Internal (i - n) = listGetUnfold i n l x := by
    induction l with
  | nil => intro n _; rfl
  | cons a as ih =>
      intro n hn
      rw [List.cons_append,
          show listGetUnfold i n (a :: as) x =
            Blaster.dite' (n = i) (fun _ => some a)
              (fun _ => listGetUnfold i (n + 1) as x) from rfl]
      by_cases h : n = i
      · rw [Blaster.dite'_reduce_pos h, show i - n = 0 by omega]
        change (a :: (as ++ x))[0]? = some a
        rw [List.getElem?_cons_zero]
      · have hlt : n < i := by omega
        rw [Blaster.dite'_reduce_neg h, show i - n = (i - (n + 1)) + 1 by omega]
        change (a :: (as ++ x))[(i - (n + 1)) + 1]? = listGetUnfold i (n + 1) as x
        rw [List.getElem?_cons_succ]
        exact ih (n + 1) (by omega)

protected theorem list_get?_unfold {α : Type u} (n : Nat) (l : List α) (i : Nat) :
    l.get?Internal i = listGetUnfold i 0 (l.take n) (l.drop n) := by
  have h := Blaster.list_get?_unfold_aux (l.take n) (l.drop n) i 0 (Nat.zero_le i)
  rw [List.take_append_drop] at h
  simpa using h

end Blaster
