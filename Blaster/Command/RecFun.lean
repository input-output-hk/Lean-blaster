import Lean

open Lean Meta

namespace Blaster.Tactic

/-! Proof by functional induction of the replacement of a recursive function application by an
    application of the function the optimizer found to have the same body. -/

/-- Return `true` iff `g` closes with a hypothesis `∀ …, a₁ = b₁ → … → False` whose premises close
    by `rfl`, e.g., the hypothesis of a catch-all alternative excluding the ones before it. -/
private def closeByFalseHyp (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← forallTelescopeReducing (← instantiateMVars d.type) fun _ b => pure b.isFalse do
      continue
    let s ← saveState
    try
      let f ← mkFreshExprMVar (mkConst ``False)
      g.assign (← mkFalseElim (← g.getType) f)
      for p in ← f.mvarId!.apply (mkFVar d.fvarId) do
        unless ← p.isAssigned do p.refl
      return true
    catch _ => s.restore
  return false

/-- Return `g` rewritten with the equation lemmas of `n` without hypotheses, i.e., with `n`
    unfolded where its arguments select an alternative, and whether a lemma applied. -/
private def rewriteWithEqns (g : MVarId) (n : Name) : MetaM (MVarId × Bool) := g.withContext do
  let some eqns ← getEqnsFor? n | return (g, false)
  let mut g := g
  let mut progress := false
  for e in eqns do
    let s ← saveState
    try
      let r ← g.rewrite (← g.getType) (← mkConstWithFreshMVarLevels e)
      -- NOTE: a lemma with hypotheses applies only after the case analysis that proves them
      unless r.mvarIds.isEmpty do throwError "conditional equation lemma"
      g ← g.replaceTargetEq r.eNew r.eqProof
      progress := true
    catch _ => s.restore
  return (g, progress)

/-- Return the fvar arguments of inductive type of the applications of `n` in `e`. -/
private def discriminants (e : Expr) (n : Name) : MetaM (Array FVarId) := do
  let apps ← IO.mkRef (#[] : Array Expr)
  forEachExpr e fun t => do if t.isAppOf n then apps.modify (·.push t)
  let mut out := #[]
  for t in ← apps.get do
    for a in t.getAppArgs do
      let .fvar x := a | continue
      let .const c _ := (← whnfD (← x.getType)).getAppFn | continue
      if (← getEnv).find? c |>.any (·.isInductive) then
        unless out.contains x do out := out.push x
  return out

/-- Given `g`, a case of the induction comparing an alternative of the recursive function with an
    application of `rf`, return the goals left after:
     - `rfl`, or a hypothesis of the case excluding it;
     - otherwise, unfolding `rf` by its equation lemmas, then `rfl`;
     - otherwise, a case analysis on the first discriminant of `rf`, and the same on each case.
-/
private partial def closeCase (g : MVarId) (rf : Name) : MetaM (List MVarId) := g.withContext do
  if ← g.isAssigned then return []
  let s ← saveState
  try g.refl; return [] catch _ => s.restore
  if ← closeByFalseHyp g then return []
  let (g, progress) ← rewriteWithEqns g rf
  if progress then
    let s ← saveState
    try g.refl; return [] catch _ => s.restore
    return [g]
  let some x := (← discriminants (← instantiateMVars (← g.getType)) rf)[0]? | return [g]
  let s ← saveState
  let subs ← try g.cases x catch _ => s.restore; return [g]
  subs.toList.flatMapM fun sg => closeCase sg.mvarId rf

/-- Given `g : f = h` of functions, return `g` as `f x₁ … xₙ = h x₁ … xₙ` by function
    extensionality, with the applications beta reduced. -/
private partial def introFunext (g : MVarId) : MetaM MVarId := g.withContext do
  let some (ty, _, _) := (← instantiateMVars (← g.getType)).eq? | return g
  unless (← whnf ty).isForall do return g
  let [g] ← g.apply (← mkConstWithFreshMVarLevels ``funext) | return g
  let (_, g) ← g.intro1
  let g ← g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some (α, l, r) := t.eq? | return g
    g.replaceTargetDefEq (mkApp3 t.getAppFn α l.headBeta r.headBeta)
  introFunext g

/-- Given `g : f args = rhs`, return the goals left by the unfolding induction principle `ind` of
    `f` with the motive `fun ts r => r = rhs[ts]`, each case rewritten with the induction
    hypotheses `f ys = rhs[ys]` and closed by `closeCase`.
    Return `none` when the targets of `args` are not distinct variables free in the parameters. -/
private def induction (g : MVarId) (f : Name) (us : List Level) (ind : Name) (info : FunIndInfo) :
    MetaM (Option (List MVarId)) := g.withContext do
  let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).eq? | return none
  let .const rf _ := rhs.getAppFn | return none
  let args := lhs.getAppArgs
  let mut params := #[]
  let mut targets := #[]
  for h : i in [:args.size] do
    match info.params[i]? with
    | some .param => params := params.push args[i]
    | some .target => targets := targets.push args[i]
    | _ => pure ()
  unless targets.all (·.isFVar) && targets.toList.eraseDups.length == targets.size &&
      !params.any (·.hasAnyFVar (targets.map (·.fvarId!)).contains) do
    return none
  let lvls := (us.zip info.levelMask.toList).filterMap fun (u, b) => if b then some u else none
  let motive ← withLocalDeclD `r (← inferType lhs) fun r => do
    mkLambdaFVars (targets.push r) (← mkEq r rhs)
  let mut left := []
  for c in ← g.apply (mkAppN (mkConst ind lvls) (params.push motive)) do
    let (_, c) ← c.intros
    let c ← c.withContext do
      let mut c ← c.replaceTargetDefEq (← whnfR (← instantiateMVars (← c.getType))).headBeta
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).headBeta
        let some (_, l, _) := ty.eq? | continue
        unless l.getAppFn.isConstOf f do continue
        c ← c.withContext do
          let s ← saveState
          try
            let r ← c.rewrite (← c.getType) (← mkExpectedTypeHint (mkFVar d.fvarId) ty)
            c.replaceTargetEq r.eNew r.eqProof
          catch _ => s.restore; pure c
      pure c
    left := left ++ (← closeCase c rf)
  return some left

/-- Return `true` iff `e` mentions the constant `f`. -/
private def mentions (e : Expr) (f : Name) : Bool := (e.find? (·.isConstOf f)).isSome

/-- Return `e` with its head unfolded, by delta and by projection of an instance, up to a function
    with a functional induction principle (e.g., `xs == ys` up to the function implementing it),
    and that principle. -/
private partial def unfoldToInduct (e : Expr) : MetaM (Option (Expr × Name)) := do
  match e.getAppFn with
  | .const c _ =>
    if let some ind ← getFunInduct? (unfolding := true) (cases := false) c then return some (e, ind)
    let some e ← unfoldDefinition? e | return none
    unfoldToInduct e.headBeta
  | .proj .. =>
    let some f ← reduceProj? e.getAppFn | return none
    unfoldToInduct (mkAppN f e.getAppArgs).headBeta
  | _ => return none

/-- Return a proof of the closed `∀ xs, lhs = rhs` by induction on the recursive function `f` that
    `lhs` unfolds to, each goal it leaves closed by `close` with `f` added to `busy`.
    Return `none` when `f` is in `busy`, the induction does not apply, or a goal mentions `f` or is
    not closed.
    NOTE: `rhs` is unfolded as `lhs`, since the optimizer compared the bodies of both functions. -/
def proveRecFunEq (stmt : Expr) (busy : NameSet) (close : NameSet → MVarId → MetaM Bool) :
    MetaM (Option Expr) := do
  let m ← mkFreshExprMVar stmt
  let (_, g) ← m.mvarId!.intros
  let g ← introFunext g
  let res? ← g.withContext do
    let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).eq? | return none
    let some (lhs, ind) ← unfoldToInduct lhs | return none
    let .const f us := lhs.getAppFn | return none
    if busy.contains f then return none
    let some info ← getFunIndInfoForInduct? ind | return none
    let rhs := ((← unfoldToInduct rhs).map (·.1)).getD rhs
    let g ← g.replaceTargetDefEq (← mkEq lhs rhs)
    let args := lhs.getAppArgs
    let gen := (Array.range args.size).filterMap fun i =>
      if info.params[i]? matches some .target && !args[i]!.isFVar then
        some ({ expr := args[i]! } : GeneralizeArg)
      else none
    let g ← if gen.isEmpty then pure g else (·.2) <$> g.generalize gen
    return (← induction g f us ind info).map (f, ·)
  let some (f, left) := res? | return none
  for l in left do
    -- the induction hypotheses mention `f`
    let l ← l.withContext do
      let mut l := l
      for d in (← getLCtx).decls.toArray.reverse do
        let some d := d | continue
        if d.isImplementationDetail then continue
        if (← isProp d.type) && mentions (← instantiateMVars d.type) f then l ← l.clear d.fvarId
      pure l
    let t ← instantiateMVars (← l.getType)
    if t.hasMVar || mentions t f then return none
    unless ← close (busy.insert f) l do return none
  let pf ← instantiateMVars m
  return if pf.hasMVar then none else some pf

end Blaster.Tactic
