import Blaster.StateMachine
open Blaster.StateMachine

/-! Regression for the FFI's erasure of parameters on uninterpreted sort
constructors. `find?` uses a predicate on the singleton `Unit × Unit`, while
`filter` and `any` introduce distinct predicates on `Request`. If their
`@@ArrowT2` instantiations share one Z3 sort, the function extensionality
axioms become inconsistent and both `#kind` and direct `#blaster` falsely
report `Valid`. The request transition violates `pending = []` at depth 1. -/

namespace Tests.StateMachine.FFIArrowSortSoundness

structure Request where
  job : Bool
  cluster : Bool
structure S where
  revisions : List (Unit × Unit)
  approvals : List Bool
  pending : List Request
inductive I where
  | approve | request (cluster : Bool) | complete (cluster : Bool)
private def approval : Bool := false
private def request (cluster : Bool) : Request := ⟨true,cluster⟩
private def initial : S := {
  revisions := [((),())]
  approvals := []
  pending := []
}
private def authorized (s : S) : Bool :=
  (s.revisions.find? (fun x => x.1 == ())).isSome
private def step (i : I) (s : S) : S :=
  match i with
  | .approve =>
      if authorized s then
        {s with approvals := [approval]}
      else s
  | .request cluster =>
      {s with pending := request cluster :: s.pending.filter (fun old => old.job != true)}
  | .complete cluster =>
      let req := request cluster
      let pending := s.pending.any (fun old => old.job == req.job && old.cluster == req.cluster)
      if pending then
        {s with pending := []}
      else s
private def inv (s : S) : Prop :=
  (s.approvals = [] ∨ s.approvals = [approval]) ∧
  s.pending = []
def machine : StateMachine I S where
  init _ := initial
  next input state := step input state
  assumptions _ _ := True
  invariants _ state := inv state

/-- error: ❌ Falsified -/
#guard_msgs (error) in
#bmc (backend: ffi) (gen-cex: 0) (max-depth: 1) [machine]

/-- error: ❌ Falsified -/
#guard_msgs (error) in
#kind (backend: ffi) (gen-cex: 0) (max-depth: 1) [machine]

/-- error: ❌ Falsified -/
#guard_msgs (error) in
#blaster (backend: ffi) (gen-cex: 0) [∀ (s : S) (i : I), inv (step i s)]

end Tests.StateMachine.FFIArrowSortSoundness
