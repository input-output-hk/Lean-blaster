import Lean
import Blaster

/-! Numerals above `largeNumeralBits` are defined once in the Smt query and shared. -/

namespace Test.SmtLargeNumeral

open Lean Elab Command Term Meta Blaster.Smt Blaster.Optimize Blaster.Options

/-! ## natToDecimal agrees with Nat.repr -/

#guard
  let ks := [0, 1, 17, 18, 19, 35, 36, 37, 71, 72, 73, 300]
  ks.all fun k => ks.all fun j =>
    [10 ^ k - 1, 10 ^ k, 10 ^ k + 1, 10 ^ k + 10 ^ j, 7 * 10 ^ k + 3 * 10 ^ j, 3 ^ k * 2 ^ j].all
      fun n => natToDecimal n == Nat.repr n
#guard natToDecimal (2 ^ 20000 + 1) == Nat.repr (2 ^ 20000 + 1)

/-! ## Each large numeral is defined exactly once and used by name -/

/-- Commands defining a numeral, and longest assertion, in the query generated for `stx`. -/
def queryInfo (stx : Syntax) : TermElabM (Array String × Nat) := do
  let e ← instantiateMVars (← withSynthesize (postpone := .partial) <| elabTerm stx none)
  let sOpts := { (default : BlasterOptions) with onlySmtLib := true, dumpSmtLib := true }
  let env := { (default : TranslateEnv) with optEnv.options.solverOptions := sOpts }
  let (_, env) ← IO.FS.withIsolatedStreams (Translate.main e (logUndetermined := false) |>.run env) <&> (·.2)
  let cmds := env.smtEnv.smtCommands
  let defs := cmds.filterMap fun
    | .defineFun _ nm _ _ (.DecTerm _) => some (toString nm)
    | _ => none
  let size := cmds.foldl (init := 0) fun acc c =>
    match c with
    | .assertTerm t => max acc (toString t).length
    | _ => acc
  return (defs, size)

/-- `x` and `y` are compared to `2 ^ 4096` as `Int` and as `Nat`, and `x` to its opposite. -/
def bounded (x : Int) (y : Nat) : Prop :=
  x < 2 ^ 4096 → -(2 ^ 4096) ≤ x → y < 2 ^ 4096 → x + y < 2 ^ 4097

#eval show TermElabM Unit from do
  let (defs, size) ← queryInfo (← `(∀ (x : Int) (y : Nat), bounded x y))
  -- one definition for 2 ^ 4096 and one for 2 ^ 4097
  unless defs.size == 2 && defs.toList.eraseDups.length == 2 do
    throwError "unexpected numeral definitions: {defs}"
  -- 2 ^ 4096 has 1234 digits
  unless size < 1000 do throwError "large numeral printed in an assertion ({size} characters)"

#eval show TermElabM Unit from do
  let (defs, _) ← queryInfo (← `(∀ (x y : Int), x < 1000 → y < 2 ^ 64 → x + y < 2 ^ 65))
  unless defs.isEmpty do throwError "small numerals must be kept inline: {defs}"

/-! ## Verdicts -/

#blaster [∀ (x : Int) (y : Nat), bounded x y]
#blaster [∀ (x : Int), x < -(2 ^ 4096) → x < 2 ^ 4096]
#blaster [∀ (x y : Nat), x < 2 ^ 4096 → y ≤ x → y < 2 ^ 4096]
#blaster (gen-cex: 0) (solve-result: 1) [∀ (x : Int), x < 2 ^ 4096 → x < 2 ^ 4096 - 1]
#blaster (gen-cex: 0) (solve-result: 1) [∀ (x : Nat), x < 2 ^ 4096]
#blaster (gen-cex: 0) (solve-result: 1) [∀ (x : Int), -(2 ^ 4096) ≤ x]

end Test.SmtLargeNumeral
