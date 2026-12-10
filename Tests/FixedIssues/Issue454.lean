import Blaster.StateMachine

namespace BlasterNestedParamRepro

open Blaster.StateMachine

structure Inner (A B : Type) where
  a : A
  b : B

structure Outer (X Y Z : Type) where
  x : X
  y : Y
  z : Z

def machine : StateMachine Bool (Outer (Inner Bool Bool) Bool Bool) where
  init _ := ⟨⟨false, false⟩, false, false⟩
  next _ s := s
  assumptions _ _ := True
  invariants _ s := s.x.a = false

#kind (backend: smtlib) (max-depth: 1) [machine]

end BlasterNestedParamRepro
