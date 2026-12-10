import Blaster.StateMachine

namespace BlasterTypeParamRepro

open Blaster.StateMachine

structure Carrier where
  T : Type

structure BoxCore (T : Type) where
  value : T

abbrev Box (C : Carrier) := BoxCore C.T

abbrev concrete : Carrier := {T := Bool}

def machine : StateMachine Bool (Box concrete) where
  init _ := ⟨false⟩
  next _ s := s
  assumptions _ _ := True
  invariants _ s := s.value = false

#bmc (backend: smtlib) (max-depth: 1) [machine]
#kind (backend: smtlib) (max-depth: 1) [machine]

end BlasterTypeParamRepro
