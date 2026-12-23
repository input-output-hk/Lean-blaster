import Lean
import Blaster.Optimize

open Lean Meta Elab

namespace Blaster.Tactic

/-- Return `true` when `p` is built with `¬` and `∧` from `False` and the equations and comparisons
    on `Nat` and `Int`, which `omega` decides. -/
private partial def isArith (p : Expr) : Bool :=
  match p.getAppFnArgs with
  | (``Not, #[q]) => isArith q
  | (``And, #[q, r]) => isArith q && isArith r
  | (``False, #[]) => true
  | (``Eq, #[α, _, _]) | (``LT.lt, #[α, _, _, _]) | (``LE.le, #[α, _, _, _]) =>
    α.isConstOf ``Nat || α.isConstOf ``Int
  | _ => false

/-- Return `true` when `g`, an equation or a comparison on the patterns, closes by reflexivity or
    by `omega`. -/
private def closeArith (g : MVarId) : MetaM Bool := do
  if (← observing? g.refl).isSome then return true
  unless isArith (← instantiateMVars (← g.getType)) do return false
  let tac ← `(tactic| ((try simp only [Int.ofNat_eq_coe, Int.negSucc_eq, Nat.zero_eq] at *); omega))
  let s ← saveState
  try
    if (← Term.TermElabM.run' (Tactic.run g (Tactic.evalTactic tac))).isEmpty then return true
  catch _ => pure ()
  s.restore
  return false

/-- Given the Nat or Int pattern `p` of a splitter hypothesis, assign its variable so that `p` is
    `d` when `d` matches it. -/
private partial def assignPatternVar (p d : Expr) : MetaM Unit := do
  match p with
  | .mvar m => unless ← m.isAssigned do m.assign d
  | .app (.const ``Nat.succ _) q => assignPatternVar q (← mkAppM ``HSub.hSub #[d, mkNatLit 1])
  | .app (.const ``Int.ofNat _) q => assignPatternVar q (← mkAppM ``Int.toNat #[d])
  | .app (.const ``Int.negSucc _) q =>
    let n ← mkAppM ``Int.toNat #[← mkAppM ``Neg.neg #[d]]
    assignPatternVar q (← mkAppM ``HSub.hSub #[n, mkNatLit 1])
  | _ => pure ()

/-- Return `true` when `g : False` closes by an overlap hypothesis `h : ∀ ys, d₁ = p₁ → … → False`
    of the splitter, with the `ys` given by the patterns `pᵢ` and the premises closed by
    `closeArith`. -/
private def closeByOverlap (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let s ← saveState
    let (xs, _, b) ← forallMetaTelescope (← instantiateMVars d.type)
    if xs.isEmpty || !b.isFalse then
      s.restore
      continue
    for x in xs do
      if let some (_, l, r) := (← instantiateMVars (← inferType x)).eq? then assignPatternVar r l
    if ← xs.allM fun x => x.mvarId!.isAssigned <||> closeArith x.mvarId! then
      g.assign (mkAppN d.toExpr (← xs.mapM instantiateMVars))
      return true
    s.restore
  return false

/-- Return the goal left by `injections` and `subst` on `g`, `none` when they close it. -/
private def inject (g : MVarId) : MetaM (Option MVarId) := do
  match ← observing? (injections g) with
  | some .solved => return none
  | some (.subgoal g ..) => return some (← substVars g)
  | none => return some g

/-- Return `true` when the hypotheses of `g` are contradictory, by a constructor mismatch, an
    overlap hypothesis of the splitter, or `omega`. -/
private def closeContra (g : MVarId) : MetaM Bool := do
  if ← g.contradictionCore {} then return true
  let s ← saveState
  let g ← g.exfalso
  if ← closeByOverlap g <||> closeArith g then return true
  s.restore
  return false

/-- Return `true` when `g` closes, given `g` a condition of a `Blaster.dite'` built from match
    patterns or its negation, in a case of the splitter, where the discriminants are patterns and
    the overlap hypotheses are in context. -/
private partial def closeCond (g : MVarId) : MetaM Bool := g.withContext do
  if (← observing? g.refl).isSome then return true
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``And 2 then
    return ← (← g.apply (← mkConstWithFreshMVarLevels ``And.intro)).allM closeCond
  let some q := t.not? | closeArith g <||> closeContra g
  if let some (_, a, b) := q.eq? then
    if let some p ← Optimize.structNeProof? a b then
      g.assign p
      return true
  let (_, g) ← g.intro1
  let some g ← inject (← substVars (← g.casesAnd)) | return true
  closeContra g

/-- Return the branch `r` of the alternative `i` in `rhs`, a chain of `Blaster.dite'` that
    `normMatchExpr?` builds, one per alternative, with a proof of `rhs = r`, or `none` when a
    condition does not close. A chain shorter than `i` gives its last branch. -/
private def chooseBranch (rhs : Expr) (i : Nat) : MetaM (Option (Expr × Expr)) := do
  let mut e := rhs
  let mut pf ← mkEqRefl rhs
  for j in [:i + 1] do
    unless e.isAppOfArity ``Blaster.dite' 4 do break
    let c := e.getArg! 1
    let h ← mkFreshExprMVar (if j < i then mkNot c else c)
    unless ← closeCond h.mvarId! do return none
    let h ← instantiateMVars h
    let lemma := if j < i then ``Blaster.dite'_reduce_neg else ``Blaster.dite'_reduce_pos
    let red ← mkAppOptM lemma #[e.getArg! 0, c, h]
    pf ← mkEqTrans pf (← mkCongrFun (← mkCongrFun red (e.getArg! 2)) (e.getArg! 3))
    e := (e.getArg! (if j < i then 3 else 2)).beta #[h]
  return some (e, pf)

/-- Return `true` when `g : a = b` closes by reflexivity, after `injections` on the hypotheses, or
    by contradictory hypotheses. -/
private def closeLeaf (g : MVarId) : MetaM Bool := do
  if (← observing? g.refl).isSome then return true
  let s ← saveState
  let some g' ← inject g | return true
  if (← observing? g'.refl).isSome then return true
  if ← closeContra g' then return true
  s.restore
  return false

/-- Return `true` when `g : a = b` closes by `closeLeaf`, or by the splitter on `a` or `b` when it
    is a `match` application. -/
private def closeCase (g : MVarId) : MetaM Bool := g.withContext do
  if ← closeLeaf g then return true
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | return false
  let some m ← [a, b].findM? fun e => return (← matchMatcherApp? e).isSome | return false
  let gs ← try Split.splitMatch g m catch _ => return false
  gs.allM closeLeaf

/-- Return the goal `g` with its target rewritten by the hypotheses `d = p` that the splitter adds
    for the discriminants `d ∈ discrs` that are not variables, so that the `rhs` has the pattern
    `p`, or `none` when a rewrite fails. -/
private def rewriteDiscrs (g : MVarId) (discrs : Array Expr) : MetaM (Option MVarId) :=
    g.withContext do
  let mut g := g
  for d in ← getLCtx do
    let some (_, l, _) := (← instantiateMVars d.type).eq? | continue
    let t ← instantiateMVars (← g.getType)
    unless !l.isFVar && discrs.contains l && l.occurs t do continue
    let r ← try g.rewrite t d.toExpr catch _ => return none
    g ← g.replaceTargetEq r.eNew r.eqProof
  return some g

/-- Return a proof of `lhs = rhs` by the splitter of the `match` application `lhs`, in the context
    extended with the binders `bs`, or `none` when it fails. In the case of the alternative `i`,
    `rhs` is the alternative, a `match` with its patterns or the branch `i` of a `dite'` chain. -/
def proveMatchEq? (lhs rhs : Expr) (bs : List Blaster.Optimize.OpenBinder) :
    MetaM (Option Expr) := do
  let lctx ← getLCtx
  let lctx := (bs.filter (!lctx.contains ·.fvar)).reverse.foldl
    (fun l b => l.mkLocalDecl b.fvar `x b.type) lctx
  withLCtx lctx (← getLocalInstances) do
  -- a step may carry an optimizer fvar the replay did not map
  if (collectFVars (collectFVars {} lhs) rhs).fvarIds.any (!lctx.contains ·) then return none
  let some app ← matchMatcherApp? lhs | return none
  let g ← mkFreshExprMVar (← mkEq lhs rhs)
  -- without the other hypotheses, which the splitter would revert and the proof would mention
  let g' ← g.mvarId!.cleanup (indirectProps := false)
  let cases ← try Split.splitMatch g' lhs catch _ => return none
  -- the splitter leaves out the cases it closes, and the others then no longer follow the
  -- alternatives
  unless cases.length == app.alts.size do return none
  for (g', i) in cases.zipIdx do
    let some g' ← rewriteDiscrs g' app.discrs | return none
    let closed ← g'.withContext do
      if (← observing? g'.refl).isSome then return true
      if ← g'.contradictionCore {} then return true
      let some (_, a, b) := (← instantiateMVars (← g'.getType)).eq? | return false
      let some (b', pf) ← chooseBranch b i | return false
      let g'' ← mkFreshExprMVar (← mkEq a b')
      unless ← closeCase g''.mvarId! do return false
      g'.assign (← mkEqTrans (← instantiateMVars g'') (← mkEqSymm pf))
      return true
    unless closed do return none
  return some (← instantiateMVars g)

end Blaster.Tactic
