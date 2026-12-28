import Lean
import Blaster.Optimize.Env

/-! ## Rewriters for the applications of a given function

A library can register a `MetaM` procedure that rewrites the applications of one of its functions, when
running the function directly is much cheaper than normalizing its unfolded definition (e.g., an
interpreter applied to a known program). -/

open Lean

namespace Blaster.Optimize

/-- Given the arguments `args` of an application `f args`, return `some e` only when `f args = e`.

    The optimizer calls the rewriter before and after normalizing `args`. Before normalization,
    `args` may contain assigned metavariables (see `instantiateSharedMVars`). The result `e`
    - must be built with the hash-consing constructors (e.g., `mkExpr`, `mkAppNExpr`);
    - does not need to be normalized, as it is optimized afterwards;
    - must differ from `f args`, otherwise optimization does not terminate.

    NOTE: As for any optimization rule, the equality `f args = e` is trusted by Blaster. -/
abbrev AppRewriter := Array Expr → TranslateEnvT (Option Expr)

structure AppRewriterEntry where
  /-- Declaration that implements the rewriter. The rewriter is ignored in an environment that does not
      contain it: `initialize` blocks also run for modules that are loaded as native code
      (`precompileModules`) but not imported, and the rewriter may then refer to unknown constants. -/
  declName : Name
  rewriter : AppRewriter

initialize appRewriters : IO.Ref (Std.HashMap Name AppRewriterEntry) ← IO.mkRef {}

/-- Register `r`, implemented by declaration `declName`, for the applications of the function named `f`.
    To be called in an `initialize` block. -/
def registerAppRewriter (f : Name) (declName : Name) (r : AppRewriter) : IO Unit := do
  if (← appRewriters.get).contains f then
    throw $ IO.userError s!"registerAppRewriter: a rewriter is already registered for {f}"
  appRewriters.modify (·.insert f ⟨declName, r⟩)

/-- Apply the rewriter registered for `f`, if any. -/
@[inline] def rewriteApp? (f : Expr) (args : Array Expr) : TranslateEnvT (Option Expr) := do
  let .const n _ := f | return none
  let some e := (← appRewriters.get).get? n | return none
  unless (← getEnv).contains e.declName do return none
  e.rewriter args

end Blaster.Optimize
