import Blaster.Counterexample.Decode
import Blaster.Optimize.Env
import Blaster.Smt.FFI.Model

open Lean Meta Blaster.Optimize

namespace Blaster.Smt

private structure NativeAssignment where
  binding : TopLevelVar
  ast : FFI.Ast
  value : CEX.Value

private def readNativeAssignments (sess : FFI.Z3Session) : TranslateEnvT (Array NativeAssignment) := do
  let mut assignments := #[]
  for vars in (← get).smtEnv.topLevelVars do
    for v in vars.reverse do
      let term ← sess.run (FFI.buildTerm (smtSimpleVarId v.symbol))
      let ast ← sess.solver.evalAst term
      assignments := assignments.push ⟨v, ast, ← sess.ctx.readModelValue ast⟩
  return assignments

private partial def modelValueExpr : CEX.Value → Option Counterexample.SExpr
  | .numeral n => some (.atom n)
  | .bool b => some (.atom (toString b))
  | .str s => some (.string s)
  | .app ctor fields => do
    let fields ← fields.toList.mapM modelValueExpr
    return .list (.atom ctor :: fields)
  | .raw _ => none

private def nativeExportTree (type : Expr) (value : CEX.Value) : MetaM (Option Counterexample.Value) := do
  let some sexpr := modelValueExpr value | return none
  try
    return some (← Counterexample.reconstruct type sexpr).2
  catch e =>
    if e.isInterrupt then throw e
    return none

private def renderNativeModel (sess : FFI.Z3Session)
    (assignments : Array NativeAssignment) : TranslateEnvT Counterexample.Model := do
  if assignments.isEmpty then return { messages := [← sess.solver.modelStr] }
  let mut bindings := #[]
  let mut messages := #[]
  for assignment in assignments do
    let v := assignment.binding
    let raw ← sess.ctx.astToString assignment.ast
    let binding : Counterexample.Binding := { id := v.id.name, name := v.userName, type := v.type, raw }
    let decoded ← withLocalContext <| CEX.decode? v.type assignment.value
    let (binding, rendered) ← match decoded with
      | some value => do
        let tree ← withLocalContext <| nativeExportTree v.type assignment.value
        let valueStr ← ppExpr value
        let typeStr ← ppExpr v.type
        pure ({ binding with value := some value, tree }, s!"({valueStr} : {typeStr})")
      | none =>
        pure ({ binding with error := some "typed reconstruction unavailable" },
          s!"{raw} [raw Z3 value; typed reconstruction unavailable]")
    bindings := bindings.push binding
    messages := messages.push s!"{v.userName}: {rendered}"
  return { bindings, messages := messages.toList }

/-- Render native model entries for analysis paths that lack an original theorem telescope. -/
def getNativeModel (sess : FFI.Z3Session) : TranslateEnvT Counterexample.Model := do
  if !(← get).optEnv.options.solverOptions.generateCex then return {}
  renderNativeModel sess (← readNativeAssignments sess)

private def substitute (values : FVarIdMap Expr) (e : Expr) : Expr :=
  e.replace fun
    | .fvar id => values.get? id
    | _ => none

private def defaultValue? (type : Expr) : MetaM (Option Expr) := do
  if type.hasFVar || type.hasMVar || type.hasLooseBVars then return none
  let value ← withoutModifyingState <| observing? do
    let type ← whnf type
    if type.isProp then return some (mkConst ``False)
    if let .some inst ← trySynthInstance (← mkAppM ``Inhabited #[type]) then
      let value ← instantiateMVars (← mkAppOptM ``Inhabited.default #[some type, some inst])
      if !value.hasFVar && !value.hasMVar && !value.hasLooseBVars then return some (← whnf value)
    let .const name _ := type.getAppFn | return none
    let some (.inductInfo info) := (← getEnv).find? name | return none
    for ctor in info.ctors do
      if (← getConstInfoCtor ctor).numFields == 0 then
        if let some value ← CEX.decode? type (.app ctor.toString #[]) then
          return some value
    return none
  return value.join

private def decideReplay (prop : Expr) : MetaM (Option Bool) :=
  withoutModifyingState <| observing? do
    let decision ← whnf (← mkDecide prop)
    if ← isDefEq decision (mkConst ``Bool.false) then return false
    unless ← isDefEq decision (mkConst ``Bool.true) do
      throwError "could not reduce the replay proposition"
    return true

private def simplifyForReplay (body : Expr) : MetaM Expr := do
  let simplified ← withoutModifyingState <| observing? do
    let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    let (result, _) ← simp body ctx
    return result.expr
  return simplified.getD body

private structure ReplayAssessment where
  completions : Array Counterexample.Binding := #[]
  messages : List String := []
  verdict : String := "⚠️ Replay inconclusive: Lean could not evaluate this proposition"

private def assessReplay (source : Expr) (model : Array NativeAssignment)
    (complete replay : Bool) : MetaM ReplayAssessment :=
  forallTelescope source fun binders body => do
    let uncovered := "⚠️ Replay inconclusive: the model does not cover the original Lean binders"
    let mut hypothesisBinders := #[]
    let mut inputs := #[]
    let mut inputNames : Std.HashSet Name := {}
    for binder in binders do
      let decl ← binder.fvarId!.getDecl
      if ← isProp decl.type then
        hypothesisBinders := hypothesisBinders.push binder
      else
        if inputNames.contains decl.userName then return { verdict := uncovered }
        inputNames := inputNames.insert decl.userName
        inputs := inputs.push (binder, decl)
    -- Hash-consing can reuse an alpha-equivalent binder's display name.
    let shadowsInput (e : Expr) := (e.find? fun
      | .forallE name .. => inputNames.contains name
      | _ => false).isSome
    if shadowsInput body || (← binders.anyM fun b => do pure (shadowsInput (← b.fvarId!.getType))) then
      return { verdict := uncovered }
    let mut modelValues : Std.HashMap Name CEX.Value := {}
    for assignment in model do
      let name := assignment.binding.userName
      if !inputNames.contains name || modelValues.contains name then return { verdict := uncovered }
      modelValues := modelValues.insert name assignment.value
    let retained := inputs.filterMap fun (_, decl) =>
      if modelValues.contains decl.userName then some decl.userName else none
    if retained != model.map (·.binding.userName) then return { verdict := uncovered }
    let missing :=
      if complete then
        inputs.filterMap fun (binder, decl) =>
          if isTypeUniverse decl.type || modelValues.contains decl.userName then none else some binder
      else #[]
    if missing.isEmpty && !replay then return { verdict := "" }
    let mut values : FVarIdMap Expr := {}
    for (binder, decl) in inputs do
      let type := substitute values decl.type
      let value ←
        if let some modelValue := modelValues[decl.userName]? then CEX.decode? type modelValue
        else if complete && !isTypeUniverse decl.type then defaultValue? type
        else pure none
      if let some value := value then values := values.insert binder.fvarId! value
    let proposition := substitute values (← mkForallFVars hypothesisBinders body)
    let coversInputs := inputs.all fun (binder, _) => (values.get? binder.fvarId!).isSome
    let closed := !proposition.hasFVar && !proposition.hasMVar
    let decision ←
      if coversInputs && closed then do
        if let some decision ← decideReplay proposition then pure (some decision)
        else
          let prop ← simplifyForReplay proposition
          if prop.isConstOf ``False then pure (some false)
          else if prop.isConstOf ``True then pure (some true)
          else pure none
      else pure none
    let verdict :=
      match decision with
      | some false => "✅ Replay: the instantiated Lean proposition evaluates to false"
      | some true => "❌ Replay mismatch: the instantiated Lean proposition evaluates to true"
      | none =>
        if !coversInputs then uncovered
        else if !closed then "⚠️ Replay inconclusive: the instantiated proposition contains free variables"
        else "⚠️ Replay inconclusive: Lean could not evaluate this proposition"
    let body ←
      if decision.isNone && missing.any (fun b => (values.get? b.fvarId!).isSome && body.containsFVar b.fvarId!) then
        simplifyForReplay body
      else pure body
    let mut completions : Array Counterexample.Binding := #[]
    let mut messages := #[]
    for binder in missing do
      let id := binder.fvarId!
      if let some value := values.get? id then
        let decl ← id.getDecl
        let type := substitute values decl.type
        let raw := (← ppExpr value).pretty
        let binding : Counterexample.Binding := {
          id := id.name
          name := decl.userName
          type
          raw
          value := some value
          origin := some "replay-completion"
        }
        completions := completions.push binding
        let independent := !body.containsFVar id &&
          (← binders.allM fun b => do pure !(← b.fvarId!.getType).containsFVar id)
        if decision == some false || decision.isNone && independent then
          let typeStr ← ppExpr type
          messages := messages.push s!"{decl.userName}: ({raw} : {typeStr})"
    return { completions, messages := messages.toList, verdict }

/-- Complete the omitted inputs from the Lean source. The existing model is
    inspected once and shared by display and replay. No solver query is added. -/
def finishNativeCounterexample (source : Expr) (complete := true) :
    TranslateEnvT (Result × Option String) := do
  let env ← get
  let opts := env.optEnv.options.solverOptions
  unless opts.generateCex || opts.replay do return (.Falsified {}, none)
  let session := env.smtEnv.smtSession
  let model ← match session with
    | some sess => readNativeAssignments sess
    | none => pure #[]
  let snapshot ← match session with
    | some sess => if opts.generateCex then renderNativeModel sess model else pure {}
    | none => pure {}
  let assessment : MetaM _ := withoutModifyingState <| observing? <|
    assessReplay source model complete opts.replay
  let replay := (← assessment).getD {}
  let snapshot :=
    if opts.generateCex then { snapshot with replayCompletions := replay.completions, replayMessages := replay.messages }
    else snapshot
  return (.Falsified snapshot, if opts.replay then some replay.verdict else none)

/-- Replay the current model against the original proposition. -/
def replayNativeCounterexample (source : Expr) : TranslateEnvT String := do
  let some sess := (← get).smtEnv.smtSession
    | return "⚠️ Replay unavailable: select (backend: ffi)"
  let model ← readNativeAssignments sess
  let assessment : MetaM _ := withoutModifyingState <| observing? <|
    assessReplay source model false true
  return ((← assessment).getD {}).verdict

end Blaster.Smt
