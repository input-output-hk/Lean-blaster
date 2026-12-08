import Blaster.CEX.Decode

open Lean Meta

namespace Blaster.CEX

private def substitute (values : FVarIdMap Expr) (expr : Expr) : Expr :=
  expr.replace fun
    | .fvar id => Std.TreeMap.get? values id
    | _ => none

private def isGround (expr : Expr) : Bool :=
  !expr.hasFVar && !expr.hasMVar && !expr.hasLooseBVars

private def probe (action : MetaM α) : MetaM (Option α) :=
  withoutModifyingState (observing? action)

private def checkedValue (value type : Expr) : MetaM (Option Expr) := do
  let value ← instantiateMVars value
  if !isGround value || !isGround type then return none
  unless ← isDefEq (← inferType value) type do return none
  return some (← whnf value)

private def inhabitant? (type : Expr) : MetaM (Option Expr) := do
  if !isGround type then return none
  let type ← whnf type
  if type.isProp then return some (mkConst ``False)
  if let .some inst ← trySynthInstance (← mkAppM ``Inhabited #[type]) then
    let value ← mkAppOptM ``Inhabited.default #[some type, some inst]
    if let some value ← checkedValue value type then return some value
  let .const name _ := type.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  for ctor in info.ctors do
    if (← getConstInfoCtor ctor).numFields == 0 then
      if let some value ← probe (decode? type (.app ctor.toString #[])) then
        if let some value := value then return some value
  return none

private partial def collectPremises (out : Array Expr) (premise : Expr) : Array Expr :=
  let premise := premise.consumeMData
  if premise.isAppOfArity ``And 2 then
    let args := premise.getAppArgs
    collectPremises (collectPremises out args[0]!) args[1]!
  else out.push premise

private def references (expr input : Expr) : Bool :=
  (expr.find? (· == input)).isSome

private def equalityValues (premises : Array Expr) (input : Expr) : Array Expr :=
  premises.filterMap fun premise => do
    let (_, lhs, rhs) ← premise.eq?
    if lhs.consumeMData == input && !references rhs input then return rhs.consumeMData
    if rhs.consumeMData == input && !references lhs input then return lhs.consumeMData
    none

private def premiseHolds (values : FVarIdMap Expr) (premise : Expr) : MetaM Bool := do
  let premise := substitute values premise
  if !isGround premise then return false
  if let some (_, lhs, rhs) := premise.eq? then return ← isDefEq lhs rhs
  if (← whnf premise).isConstOf ``True then return true
  return (← whnf (← mkDecide premise)).isConstOf ``Bool.true

/-- Fill omitted data binders using explicit equality premises or Lean inhabitants.
    Model values already decoded into Lean stay fixed. A recovered value is retained
    only if the original premises mentioning it can be checked after substitution. -/
def complete (missing : Array Expr) (hypotheses : Array Expr)
    (known : FVarIdMap Expr) : MetaM (FVarIdMap Expr) := do
  let premises := hypotheses.foldl collectPremises #[]
  let recipes ← missing.mapM fun input => do
    return (input, ← inferType input, equalityValues premises input)
  let mut values := known
  for _ in recipes do
    let mut progress := false
    for (input, type, rhs) in recipes do
      if (Std.TreeMap.get? values input.fvarId!).isSome then continue
      let type := substitute values type
      for candidate in rhs do
        if let some (some value) ← probe (checkedValue (substitute values candidate) type) then
          values := values.insert input.fvarId! value
          progress := true
          break
    if progress then continue
    -- Choose a free input first, using a default to seed an alias cycle only if needed.
    let mut seed := none
    for (input, type, rhs) in recipes do
      if (Std.TreeMap.get? values input.fvarId!).isSome || rhs.any (! ·.isFVar) then continue
      if seed.isSome && !rhs.isEmpty then continue
      if let some (some value) ← probe (inhabitant? (substitute values type)) then
        seed := some (input.fvarId!, value)
        if rhs.isEmpty then break
    let some (id, value) := seed | break
    values := values.insert id value

  -- A rejected value can make another value's premises or type unverifiable.
  for _ in recipes do
    let mut checked := known
    let mut rejected := false
    for (input, type, _) in recipes do
      let some value := Std.TreeMap.get? values input.fvarId! | continue
      let valid ← (premises.filter (references · input)).allM fun premise =>
        return (← probe (premiseHolds values premise)) == some true
      if valid && isGround (substitute values type) then
        checked := checked.insert input.fvarId! value
      else
        rejected := true
    values := checked
    if !rejected then break
  return values

end Blaster.CEX
