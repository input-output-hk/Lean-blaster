import Blaster.Counterexample.Decode
import Blaster.Smt.Env

open Lean Blaster.Optimize

namespace Blaster.Smt

private def queryInfo (keyword : String) : TranslateEnvT String := do
  checkCancelTk?
  let input ← getProcStdIn
  input.putStrLn s!"(get-info {keyword})"
  input.flush
  let response ← getOutputEval (← getProcStdOut)
  checkCancelTk?
  return response

private def statisticPairs : List Counterexample.SExpr → Except String (List (String × Json))
  | [] => pure []
  | .atom key :: .atom text :: tail => do
      let some name := key.dropPrefix? ":" | throw "expected a Z3 statistic name"
      let value ← Json.parse text
      unless value.getNum?.isOk do throw "expected a numeric Z3 statistic"
      return (name.toString, value) :: (← statisticPairs tail)
  | _ => throw "invalid Z3 statistics response"

private def statisticsJson (text : String) : Except String Json := do
  let .list xs ← Counterexample.parse text | throw "invalid Z3 statistics response"
  return Json.mkObj (← statisticPairs xs)

private def reasonUnknown : TranslateEnvT (Option String) := do
  try
    if let some session := (← get).smtEnv.smtSession then
      let reason ← session.solver.reasonUnknown
      return if reason.isEmpty then none else some reason
    let response ← queryInfo ":reason-unknown"
    if let .ok (.list [.atom ":reason-unknown", .string reason]) := Counterexample.parse response then
      return if reason.isEmpty then none else some reason
    return none
  catch error =>
    if error.isInterrupt then throw error
    return none

/-- Capture actual backend metrics while the completed solver is still alive. -/
def recordSolverAttempt (result : Result) (durationMs : Nat) : TranslateEnvT Unit := do
  let env ← get
  unless env.smtEnv.smtSession.isSome || env.smtEnv.smtProc.isSome do return
  let (metrics, metricsError) ← try
    let data ← if let some session := env.smtEnv.smtSession then session.solver.statistics
      else queryInfo ":all-statistics"
    match statisticsJson data with
    | .ok metrics => pure (some metrics, none)
    | .error error => pure (none, some error)
  catch error =>
    if error.isInterrupt then throw error
    pure (none, some (← error.toMessageData.toString))
  let reason ← if isUndeterminedResult result then reasonUnknown else pure none
  let attempt := Json.mkObj [
    ("backend", toJson (if env.smtEnv.smtSession.isSome then "libz3" else "smtlib")),
    ("status", toJson (match result with
      | .Valid => "valid"
      | .Falsified _ => "falsified"
      | .Undetermined => "undetermined")),
    ("durationMs", toJson durationMs),
    ("seed", toJson env.optEnv.options.solverOptions.randomSeed),
    ("metrics", toJson metrics),
    ("metricsError", toJson metricsError),
    ("reasonUnknown", toJson reason)]
  modify fun state => { state with smtEnv.solverAttempts := state.solverAttempts.push attempt }

end Blaster.Smt
