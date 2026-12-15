import Blaster

-- Problem: a goal the optimizer closes by rewriting is proved by replaying its proof stack, and
--          the replay embeds in its proof the optimizer's terms and the definitions it unfolds.
--          When one of them depends on `sorryAx`, the `blaster` proof depended on `sorryAx` too,
--          with only Lean's generic "declaration uses 'sorry'" warning: `#print axioms` showed
--          `sorryAx` where the theorem should be admitted via `blasterProven`, as any other
--          reconstruction gap.
--
-- Diagnosis: nothing on the path of `blaster` rejected a reconstructed proof depending on
--            `sorryAx`; only the `#testOptimize` gate checked it, with its own walk.
-- Modifications: `proveGoalByProofStack`, the single exit of the replay, rejects a proof that
--                depends on `sorryAx` (`containsSorry`): the goal is a reconstruction gap,
--                admitted via `blasterProven` with the gap warning, and an error in the gate
--                (`admit := false`), which relies on this check instead of its own walk.
--                A theorem the replay adds or reuses for a replaced recursive function is rejected
--                when `collectAxioms` finds `sorryAx` or `blasterProven` in it.

namespace Tests.ReplaySorry

/-- warning: declaration uses 'sorry' -/
#guard_msgs in
def g (n : Nat) : Nat := if n = 0 then 0 else sorry

/-! ## A `sorry` in a definition the optimizer unfolds -/

-- the replay on the whole goal
/--
info: ✅ Valid
---
warning: blaster: reconstruction gap, admitted via `blasterProven`
the proof depends on `sorryAx`
-/
#guard_msgs in
theorem unfold_sorry : g 0 = 0 := by blaster

-- `sorryAx` is still listed, as the statement uses `g`
/--
info: 'Tests.ReplaySorry.unfold_sorry' depends on axioms: [sorryAx,
 _private.Blaster.Command.Tactic.0.Blaster.Tactic.blasterProven]
-/
#guard_msgs in
#print axioms unfold_sorry

-- `P = True`, proved from a proof of `P` by `eq_true`
/--
info: ✅ Valid
---
warning: blaster: reconstruction gap, admitted via `blasterProven`
the proof depends on `sorryAx`
-/
#guard_msgs in
theorem unfold_sorry_eq_true : (g 0 = 0) = True := by blaster

/--
info: 'Tests.ReplaySorry.unfold_sorry_eq_true' depends on axioms: [sorryAx,
 _private.Blaster.Command.Tactic.0.Blaster.Tactic.blasterProven]
-/
#guard_msgs in
#print axioms unfold_sorry_eq_true

-- an equation of foralls whose binders match, proved by `propext` from the replay of the
-- equation of their bodies (`proveForallEq`)
/--
info: ✅ Valid
---
warning: blaster: reconstruction gap, admitted via `blasterProven`
the proof depends on `sorryAx`
-/
#guard_msgs in
theorem unfold_sorry_forall_eq :
    (∀ (x y : Nat), x < y ∧ g 0 = 0) = (∀ (x y : Nat), x < y) := by blaster

/--
info: 'Tests.ReplaySorry.unfold_sorry_forall_eq' depends on axioms: [sorryAx,
 _private.Blaster.Command.Tactic.0.Blaster.Tactic.blasterProven]
-/
#guard_msgs in
#print axioms unfold_sorry_forall_eq

/-! ## A `sorry` in a term of the optimizer -/

-- NOTE: this depends on the `sorry` that the optimizer puts in the term of a `Char` literal
--       (`valid := sorry`, `backwardProof` in `Blaster/Optimize/Hypotheses.lean`). When that
--       is fixed, the warning and the axioms below change.
/--
info: ✅ Valid
---
warning: blaster: reconstruction gap, admitted via `blasterProven`
the proof depends on `sorryAx`
-/
#guard_msgs in
theorem char_ne : ¬ ('a' = 'b') := by blaster

/--
info: 'Tests.ReplaySorry.char_ne' depends on axioms: [_private.Blaster.Command.Tactic.0.Blaster.Tactic.blasterProven]
-/
#guard_msgs in
#print axioms char_ne

/-! ## A `sorry` in the termination proof of a recursive function the optimizer replaces -/

/-- warning: declaration uses 'sorry' -/
#guard_msgs in
def subNat (a : Nat) (b : Nat) : Nat :=
  if b = 0 then a
  else Nat.pred (subNat a (Nat.pred b))
decreasing_by sorry

def subNat' (a : Nat) (b : Nat) : Nat :=
  if b = 0 then a
  else Nat.pred (subNat' a (Nat.pred b))

-- the replacement of `subNat'` by `Nat.sub` is proved by the induction principle of `subNat'`
/-- info: ✅ Valid -/
#guard_msgs in
theorem sub_induct : ∀ (x y : Nat), subNat' x y = x - y := by blaster

/-- info: 'Tests.ReplaySorry.sub_induct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sub_induct

-- the theorem of the replacement of `subNat` depends on `sorryAx`, through the induction principle
-- of `subNat`: it is rejected, and the replay without it leaves a gap
/--
info: ✅ Valid
---
warning: blaster: reconstruction gap (8 steps), admitted via `blasterProven`
x y : Nat
⊢ subNat x y = x - y
-/
#guard_msgs in
theorem sub_sorry : ∀ (x y : Nat), subNat x y = x - y := by blaster

open Lean Meta Elab Tactic in
/-- Run `tac` with a theorem of `t` proved by `sorry`, or by `blasterProven` with `admitted`, in the
    cache of `mkAuxTheorem`. Fail unless `tac` replaces it there. -/
elab "with_cached_gap " admitted:("admitted ")? t:term " => " tac:tacticSeq : tactic => do
  let stmt ← elabTerm t none
  let pf ← if admitted.isSome then
      let ax := mkPrivateNameCore `Blaster.Command.Tactic `Blaster.Tactic.blasterProven
      unless (← getEnv).contains ax do throwError "unknown constant {ax}"
      pure (mkApp (mkConst ax [levelZero]) stmt)
    else mkSorry stmt false
  let planted := (← mkAuxTheorem stmt pf (cache := false)).getAppFn.constName!
  evalTactic tac
  if (auxLemmasExt.getState (← getEnv)).lemmas.toList.any (·.2.1 == planted) then
    throwError "the theorem of the cache was not replaced"

-- the theorem of the replacement of `subNat'` in the cache depends on `sorryAx`: it is not reused,
-- and the replacement is proved again
/--
info: ✅ Valid
---
warning: declaration uses 'sorry'
-/
#guard_msgs (ordering := sorted) in
theorem sub_cached_sorry : ∀ (x y : Nat), subNat' x y = x - y := by
  with_cached_gap ∀ (x y : Nat), subNat' x y = Nat.sub x y => blaster

/-- info: 'Tests.ReplaySorry.sub_cached_sorry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sub_cached_sorry

-- the same with `blasterProven`
/-- info: ✅ Valid -/
#guard_msgs in
theorem sub_cached_admitted : ∀ (x y : Nat), subNat' x y = x - y := by
  with_cached_gap admitted ∀ (x y : Nat), subNat' x y = Nat.sub x y => blaster

/-- info: 'Tests.ReplaySorry.sub_cached_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sub_cached_admitted

end Tests.ReplaySorry
