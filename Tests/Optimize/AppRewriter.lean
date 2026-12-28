import Lean
import Tests.Utils

open Lean Blaster.Optimize

namespace Tests.AppRewriter

/-! ## Test objectives to validate that the optimizer applies registered rewriters (`registerAppRewriter`) -/

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

def triple : Nat → Nat
  | 0 => 0
  | n + 1 => triple n + 3

/-- Rewrites `double n` to `2 * n` when `n` is a variable. -/
def rewriteDouble : AppRewriter := fun args => do
  let #[n] := args | return none
  unless n.isFVar do return none
  return some (← mkAppNExpr (← mkExpr (mkConst ``Nat.mul)) #[← mkNatLitExpr 2, n])

-- Without a rewriter, the recursive function is kept.
#testOptimize [ "AppRewriter_none" ] ∀ (n m : Nat), double n = m ===> ∀ (n m : Nat), m = double n

run_cmd registerAppRewriter ``double ``rewriteDouble rewriteDouble

#testOptimize [ "AppRewriter_applied" ] (norm-result: 1) ∀ (n m : Nat), double n = m ===>
  ∀ (n m : Nat), m = Nat.mul 2 n

-- The rewriter only accepts the argument once it is normalized.
#testOptimize [ "AppRewriter_normalizedArg" ] (norm-result: 1) ∀ (n m : Nat), double (0 + n) = m ===>
  ∀ (n m : Nat), m = Nat.mul 2 n

-- When the rewriter declines, the application is optimized as usual.
#testOptimize [ "AppRewriter_declined" ] ∀ (n m : Nat), double (n + n) = m ===>
  ∀ (n m : Nat), m = double (Nat.add n n)

-- A rewriter whose implementation is not in the environment is ignored.
run_cmd registerAppRewriter ``triple `Tests.AppRewriter.notImported fun args => do
  let #[n] := args | return none
  return some (← mkAppNExpr (← mkExpr (mkConst ``Nat.mul)) #[← mkNatLitExpr 3, n])

#testOptimize [ "AppRewriter_notImported" ] ∀ (n m : Nat), triple n = m ===> ∀ (n m : Nat), m = triple n

/--
error: registerAppRewriter: a rewriter is already registered for Tests.AppRewriter.double
-/
#guard_msgs in
run_cmd registerAppRewriter ``double ``rewriteDouble rewriteDouble

end Tests.AppRewriter
