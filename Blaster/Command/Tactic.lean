import Lean
import Blaster.Command.Syntax
import Blaster.Command.RecFun
import Blaster.Smt.Translate
import Blaster.Optimize
import Blaster.Logging.Basic

open Lean Elab Tactic Meta
open Blaster.Optimize Blaster.Smt Blaster.Options Blaster.Syntax

namespace Blaster.Tactic

/--
`blaster` is an SMT-based tactic that automatically proves goals using Z3.

Options:
  - `timeout`: specifying the timeout (in second) to be used for the backend smt solver (defaut: ∞)
  - `verbose:` activating debug info (default: 0)
  - `only-smt-lib`: only translating unsolved goals to smt-lib without invoking the backend solver (default: 0)
  - `only-optimize`: only perform optimization on lean specification and do not translate to smt-lib (default: 0)
  - `dump-smt-lib`: display the smt lib query to stdout (default: 0)
  - `gen-cex`: generate counterexample for falsified theorems (default: 1)
  - `unfold-depth`: specifying the number of unfolding to be performed on recursive functions (default: 100)
  - `random-seed`: seed for the random number generator (default: none)
  - `solve-result`: specify the expected result from the blaster tactic, i.e.,
                    0 for 'Valid', 1 for 'Falsified' and 2 for 'Undetermined'. (default: 0)
Example: `blaster (timeout: 10) (verbose: 1)`
-/
syntax (name := blasterTactic) "blaster" (solveOption)* : tactic

/-- Work item of `toElabForm`: a subterm to visit, or how to combine the last results
    into the conversion of `e`, the last two or the last one. -/
private inductive ElabTask where
  | visit (e : Expr)
  | bin (e : Expr) (op : Expr → Expr → Expr)
  | un (e : Expr) (op : Expr → Expr)
  deriving Inhabited

/-- Convert core Nat/Int operators, `String.append` and the raw Int literals `Int.ofNat n`,
    `Int.negSucc n` to their elaborated form, `HAdd.hAdd`, `HSub.hSub`, `HMul.hMul`, `HDiv.hDiv`,
    `HMod.hMod`, `HAppend.hAppend`, `Neg.neg` and `OfNat.ofNat`,
    so that proof term LHS patterns structurally match goal expressions.
    An operator is converted at any arity, so that `Nat.add x` and `fun y => Nat.add x y` stay
    eta-equal.
    The operator fixes the instances, so the result is definitional whatever the operand type.
    `cache` maps the subterms converted so far to their result, and each result to itself, and
    is returned extended, so each subterm is converted once, also when shared (up to binder
    names), and a result is not converted again.
    Uses an explicit stack, so a deep `e` cannot overflow the native stack. -/
def toElabForm (e : Expr) (cache : Std.HashMap Expr Expr) : Expr × Std.HashMap Expr Expr := Id.run do
  -- children are visited left to right, then combined, as a post-order recursion would
  let mut todo : Array ElabTask := #[.visit e]
  let mut done : Array Expr := #[]
  let mut cache := cache
  while !todo.isEmpty do
    let t := todo.back!
    todo := todo.pop
    match t with
    | .visit e =>
      -- `e` itself when it converts to itself, so that the nodes above it are kept
      if let some r := cache[e]? then done := done.push (if r == e then e else r)
      else match visit e with
        | .inl r => done := done.push r
        | .inr ts => todo := todo ++ ts
    | .bin e op =>
      let r := op done.pop.back! done.back!
      cache := cache.insert e r
      if r != e then cache := cache.insert r r
      done := done.pop.pop.push r
    | .un e op =>
      let r := op done.back!
      cache := cache.insert e r
      if r != e then cache := cache.insert r r
      done := done.pop.push r
  return (done.back!, cache)
where
  /-- Tasks that convert `a` and `b`, then combine them with `op`, in reverse order since `todo`
      is a stack. -/
  bin (e : Expr) (op : Expr → Expr → Expr) (a b : Expr) : Array ElabTask :=
    #[.bin e op, .visit b, .visit a]
  /-- The converted leaf `e`, or the tasks converting it. -/
  visit (e : Expr) : Expr ⊕ Array ElabTask :=
  match e with
  | .const ``Nat.add _ => .inl (binOp ``HAdd.hAdd Nat.mkType Nat.mkInstHAdd)
  | .const ``Nat.sub _ => .inl (binOp ``HSub.hSub Nat.mkType Nat.mkInstHSub)
  | .const ``Nat.mul _ => .inl (binOp ``HMul.hMul Nat.mkType Nat.mkInstHMul)
  -- `/` and `%` on Nat elaborate to `HDiv.hDiv`/`HMod.hMod`, the raw forms come from the optimizer
  -- or an unfold step
  | .const ``Nat.div _ => .inl (binOp ``HDiv.hDiv Nat.mkType Nat.mkInstHDiv)
  | .const ``Nat.mod _ => .inl (binOp ``HMod.hMod Nat.mkType Nat.mkInstHMod)
  | .const ``Int.add _ => .inl (binOp ``HAdd.hAdd Int.mkType Int.mkInstHAdd)
  | .const ``Int.sub _ => .inl (binOp ``HSub.hSub Int.mkType Int.mkInstHSub)
  | .const ``Int.mul _ => .inl (binOp ``HMul.hMul Int.mkType Int.mkInstHMul)
  | .const ``Int.ediv _ => .inl (binOp ``HDiv.hDiv Int.mkType Int.mkInstHDiv)
  | .const ``Int.emod _ => .inl (binOp ``HMod.hMod Int.mkType Int.mkInstHMod)
  | .const ``Int.neg _ => .inl (mkApp2 (mkConst ``Neg.neg [0]) Int.mkType Int.mkInstNeg)
  | Expr.app (Expr.const ``Int.ofNat _) (Expr.lit (Literal.natVal n)) => .inl (mkIntLit n)
  -- `Int.negSucc n` denotes `-(n+1)`.
  | Expr.app (Expr.const ``Int.negSucc _) (Expr.lit (Literal.natVal n)) => .inl (mkIntLit (.negSucc n))
  -- `++` on String elaborates to `HAppend.hAppend`, the optimizer works on `String.append`
  | .const ``String.append _ => .inl (binOp ``HAppend.hAppend (mkConst ``String)
      (mkApp2 (mkConst ``instHAppendOfAppend [0]) (mkConst ``String) (mkConst ``String.instAppend)))
  -- an unchanged node is kept, so that the result shares the subterms of `e`; the children
  -- are read off `e`, as the patterns above would rebuild the head of an application
  | .app .. => .inr (bin e e.updateApp! e.appFn! e.appArg!)
  -- the conversion is syntactic, so it applies below binders too
  | .lam .. => .inr (bin e e.updateLambdaE! e.bindingDomain! e.bindingBody!)
  | .forallE .. => .inr (bin e e.updateForallE! e.bindingDomain! e.bindingBody!)
  | .mdata _ b => .inr #[.un e e.updateMData!, .visit b]
  | .proj _ _ b => .inr #[.un e e.updateProj!, .visit b]
  | _ => .inl e
  /-- The homogeneous operator `op` on `α`, with its instance `inst`, before its operands. -/
  binOp (op : Name) (α inst : Expr) : Expr := mkApp4 (mkConst op [0, 0, 0]) α α α inst

/-- The optimizer binders `optBinders` (see `Blaster.Optimize.OptBinders`) paired by position with
    `xs`, without the positions of the binders dropped before they were opened. -/
def pairBinders (optBinders : Array (Option FVarId)) (xs : Array α) : Array FVarId × Array α :=
  ((optBinders.zip xs).filterMap fun (o, x) => o.map (·, x)).unzip

/-- Replace optimizer-context FVarIds with goal-context FVarIds in the proof steps that `applies`
    accepts. The goal binders among those a step was pushed below are dropped, as the replay
    introduces them. -/
def substProofStackFVars (steps : Array Blaster.Optimize.ProofStep)
    (optBinders goalFVarIds : Array FVarId)
    (applies : Blaster.Optimize.ProofStep → Bool := fun _ => true) :
    Array Blaster.Optimize.ProofStep :=
  if optBinders.isEmpty then steps
  else
    let n := min optBinders.size goalFVarIds.size
    let from_ := (optBinders[:n].toArray).map mkFVar
    let to_ := (goalFVarIds[:n].toArray).map mkFVar
    let goal : Std.HashSet FVarId := optBinders[:n].foldl (·.insert ·) {}
    let binders (bs : List Blaster.Optimize.OpenBinder) := bs.filterMap fun b =>
      if goal.contains b.fvar then none else some { b with type := b.type.replaceFVars from_ to_ }
    steps.map fun s => if !applies s then s else match s with
      | .rewrite proof symm bs => .rewrite (proof.replaceFVars from_ to_) symm (binders bs)
      | .exact proof => .exact (proof.replaceFVars from_ to_)
      | .resolve f ps n bs => .resolve f (ps.map (·.replaceFVars from_ to_)) n (binders bs)
      | .eta f ps n bs =>
        .eta (f.replaceFVars from_ to_) (ps.map (·.replaceFVars from_ to_)) n (binders bs)
      | .recFun l r bs => .recFun (l.replaceFVars from_ to_) (r.replaceFVars from_ to_) (binders bs)
      | s => s

/-- The binders of `ys` that `idx` matches, and the binders of `xs` they stand for. -/
private def matchedPairs (xs ys : Array Expr) (idx : Array (Option Nat)) :
    Array Expr × Array Expr := Id.run do
  let mut f := #[]
  let mut t := #[]
  for j in [:ys.size] do
    if let some i := idx[j]! then
      f := f.push ys[j]!
      t := t.push xs[i]!
  return (f, t)

/-- Return the index of the binder of `xs` that each binder `y` of `ys` stands for, given the
    binders eliminated by the COI rule on each side (`xElim` and `yElim`).
    Its candidates are the `xs` after the previous match (only the kept ones when `y` is kept).
    `y` is matched with:
     - the first candidate with its name, when the `ys` from `y` on carry that name as many times;
     - otherwise the first candidate with its type, among those with its name if any.
    An eliminated `y` without a match gets `none`. Return `none` when a kept `y` has no match. -/
def matchBinders (ys xs : Array Expr) (xElim yElim : Array Bool) :
    MetaM (Option (Array (Option Nat))) := do
  let mut idx := #[]
  let mut next := 0
  for j in [:ys.size] do
    let n ← ys[j]!.fvarId!.getUserName
    let later := (List.range' next (xs.size - next)).filter fun i => yElim[j]! || !xElim[i]!
    let (f, t) := matchedPairs xs (ys.extract 0 j) idx
    let ty := (← inferType ys[j]!).replaceFVars f t
    let named ← later.filterM fun i => return (← xs[i]!.fvarId!.getUserName) == n
    let carried ← (ys.extract j ys.size).filterM fun y => return (← y.fvarId!.getUserName) == n
    let found ← if !named.isEmpty && named.length == carried.size then pure named.head?
      else (if named.isEmpty then later else named).findM? fun i => do
        isDefEq (← inferType xs[i]!) ty
    match found with
    | some i =>
      idx := idx.push (some i)
      next := i + 1
    | none =>
      unless yElim[j]! do return none
      idx := idx.push none
  return some idx

/-- `true` iff `e` contains a `let` binding anywhere.
    `noLet` holds subterms known to have no `let`, which are skipped, and is returned extended,
    so each subterm is visited once, also when shared (up to binder names).
    Tail recursive on a stack of pending subterms, so a deep `e` cannot overflow. -/
private partial def hasLet (e : Expr) (noLet : Std.HashSet Expr) : Bool × Std.HashSet Expr :=
  go [(e, false)] noLet
where
  -- `(e, true)` marks `e` as explored, once all its subterms were
  go : List (Expr × Bool) → Std.HashSet Expr → Bool × Std.HashSet Expr
  | [], noLet => (false, noLet)
  | (e, true) :: es, noLet => go es (noLet.insert e)
  | (e, false) :: es, noLet =>
    if noLet.contains e then go es noLet else
    match e with
    | .letE .. => (true, noLet)
    | .app f a => go ((f, false) :: (a, false) :: (e, true) :: es) noLet
    | .lam _ t b _ => go ((t, false) :: (b, false) :: (e, true) :: es) noLet
    | .forallE _ t b _ => go ((t, false) :: (b, false) :: (e, true) :: es) noLet
    | .mdata _ b => go ((b, false) :: (e, true) :: es) noLet
    | .proj _ _ b => go ((b, false) :: (e, true) :: es) noLet
    | _ => go es noLet

/-- `true` iff `e` contains `sorryAx` anywhere.
    Tail recursive on a stack of pending subterms, so a deep `e` cannot overflow, as core's
    `Expr.hasSorry` does. Each compound subterm is explored once, by pointer, also when shared,
    and an atom is matched at each of its occurrences, so the cost is linear in the edges of
    the DAG of `e`, not in the size of its tree. -/
private partial def containsSorry (e : Expr) : Bool :=
  go [e] {}
where
  go : List Expr → Std.HashSet PtrExpr → Bool
  | [], _ => false
  | e :: es, seen =>
    match e with
    | .const ``sorryAx _ => true
    | .bvar .. | .fvar .. | .mvar .. | .sort .. | .const .. | .lit .. => go es seen
    | _ =>
      let (visited, seen) := seen.containsThenInsert ⟨e⟩
      if visited then go es seen else
      match e with
      | .app f a => go (f :: a :: es) seen
      | .lam _ t b _ | .forallE _ t b _ => go (t :: b :: es) seen
      | .letE _ t v b _ => go (t :: v :: b :: es) seen
      | .mdata _ b | .proj _ _ b => go (b :: es) seen
      | _ => go es seen

/-- Memo of `toElabForm` and `hasLet` over one replay, shared by every `canonicalForm` call. -/
private structure CanonCache where
  /-- `toElabForm` of the subterms converted so far, each the result of the `Core.transform` of
      `canonicalForm`, so the canonical form of each, and each result mapped to itself. -/
  converted : Std.HashMap Expr Expr := {}
  /-- The subterms known to have no `let`. -/
  noLet : Std.HashSet Expr := {}

/-- Instantiate every `let` and `have` of `e` with its value. -/
private def zetaLets (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | _ => return .continue)

/-- The one spelling of the replay, so that the user and optimizer spellings of a term agree:
    no `let`, no beta redex, `((n : Nat) : Int)` written `Int.ofNat n`, Nat numerals under
    `Int.ofNat` and `Int.negSucc` raw literals, then `toElabForm`. Subterms in `cache` are not
    visited again; the result is `e` itself when `e` is canonical. -/
private def canonicalForm (cache : IO.Ref CanonCache) (e : Expr) : MetaM Expr := do
  -- taken out of the ref, so that the maps are updated in place; a throw below leaves the ref
  -- empty, and nothing reads it again: the cache lives for one `applyProofStack` call, which
  -- the exception leaves
  let { converted, noLet } ← cache.swap {}
  let (l, noLet) := hasLet e noLet
  -- `e` in place of an equal `c`, so that the result keeps the objects of the input
  let same (c e : Expr) := if c == e then e else c
  -- the raw literal of a Nat numeral
  let raw? (n : Expr) :=
    if n.isAppOfArity ``OfNat.ofNat 3 && (n.getArg! 2).isAppOf ``instOfNatNat then
      some (n.getArg! 1)
    else none
  let ofNat (n : Expr) := mkApp (mkConst ``Int.ofNat) ((raw? n).getD n)
  -- the nodes entered and not yet left, innermost last, since `post` gets a node rebuilt from the
  -- results of its children
  let entered ← IO.mkRef (#[] : Array Expr)
  let e ← if l then zetaLets e else pure e
  let e ← Core.transform e
    (pre := fun e => do
      if let some c := converted[e]? then return .done (same c e)
      entered.modify (·.push e)
      return .continue)
    (post := fun e => do
      let orig := (← entered.get).back!
      entered.modify (·.pop)
      -- the node entered, when its children are left as they were
      let e := same e orig
      return match e with
      -- the optimizer keeps applied lambdas reduced, without a step; the result is visited
      -- again for the redexes substituting the arguments creates
      | .app .. => if e.getAppFn.isLambda then .visit e.headBeta else .done <| match e with
        | .app (.app (.app (.const ``Nat.cast _) _) (.const ``instNatCastInt _)) n => ofNat n
        -- the spelling left by the unfold step of `Nat.cast`
        | .app (.app (.app (.const ``NatCast.natCast _) _) (.const ``instNatCastInt _)) n => ofNat n
        | .app (.const ``Int.ofNat _) n => match raw? n with
          | some r => mkApp (mkConst ``Int.ofNat) r
          | none => e
        | .app (.const ``Int.negSucc _) n => match raw? n with
          | some r => mkApp (mkConst ``Int.negSucc) r
          | none => e
        | _ => e
      | _ => .done e)
  let (e, converted) := toElabForm e converted
  cache.set { converted, noLet }
  return e

/-- The step proof `p` with its statement in the spelling of `canonicalForm`, as the goal is, since
    a lemma applied to a literal states it in its own spelling, e.g. `Int.ofNat 3`. For `rewrite`,
    which reads the statement off the proof's type. -/
private def withCanonicalType (cache : IO.Ref CanonCache) (p : Expr) : MetaM Expr := do
  let ty ← inferType p
  let ty' ← canonicalForm cache ty
  if ty' == ty then return p else mkExpectedTypeHint p ty'

/-- Return `true` only when the kernel accepts `proof` in the replay's context, e.g., a step proof
    or a binder value built from the replay's records. Such a term is ill-typed when built on a
    hypothesis left out of normal form by the replay. A leftover metavariable also fails. -/
private def wellTypedStep (proof : Expr) : MetaM Bool := do
  unless proof.hasFVar do return true
  return Kernel.check (← getEnv) (← getLCtx) (← instantiateMVars proof) matches .ok _

/-- Throw on a step proof that `wellTypedStep` rejects. -/
private def checkHypStep (g : MVarId) (proof : Expr) : MetaM Unit := do
  unless ← g.withContext (wellTypedStep proof) do throwError "ill-typed proof step"

/-- A rewrite step pushed below binders the replay does not introduce (of a `∃`, a `fun`, a nested
    `∀`), out of the reach of `kabstract`. `thm` is its proof closed over the `binders` it
    mentions (outermost first), instantiated by matching as the arguments of a lemma. A step out
    of binders, which `kabstract` applies, has none, and is `outside`. -/
private structure BinderStep where
  thm : Expr
  symm : Bool
  binders : Nat
  outside : Bool := false
  deriving Inhabited

/-- Given `ps` pushed below the binders `bs` (innermost first), return:
     - `ps` closed over the binders of `bs` not introduced by the replay that they mention,
       directly or through the type of another binder (outermost first);
     - the number of these binders.
    Return `none` when the replay cannot map an fvar of `ps` or of a binder type. -/
private def closeAllOverBinders (ps : Array Expr) (bs : List Blaster.Optimize.OpenBinder) :
    MetaM (Option (Array Expr × Nat)) := do
  let lctx ← getLCtx
  let bs := bs.filter (!lctx.contains ·.fvar)
  -- an fvar in neither the context nor `bs`
  if ps.any (·.hasAnyFVar (fun f => !lctx.contains f && !bs.any (·.fvar == f))) then return none
  if bs.isEmpty then return some (ps, 0)
  let mut need : Std.HashSet FVarId :=
    ps.foldl (fun s p => (collectFVars {} p).fvarIds.foldl (·.insert ·) s) {}
  for b in bs do
    if need.contains b.fvar then
      need := (collectFVars {} b.type).fvarIds.foldl (·.insert ·) need
  let xs := (bs.filter (need.contains ·.fvar)).reverse
  let lctx' := xs.foldl (fun l b => l.mkLocalDecl b.fvar `x b.type) lctx
  let thms ← withLCtx lctx' (← getLocalInstances) do
    ps.mapM (mkLambdaFVars (xs.map (mkFVar ·.fvar)).toArray)
  -- the type of a binder may mention one that was not recorded
  if thms.any (·.hasAnyFVar (!lctx.contains ·)) then return none
  return some (thms, xs.length)

/-- The step `p`, pushed below `bs` (innermost first), closed over those the replay does not
    introduce. `outside` when there are none, or when `p` is an instance free of them, which
    `kabstract` finds anywhere. `none` when the replay cannot map an fvar of `p`. -/
private def closeOverBinders (p : Expr) (symm : Bool) (bs : List Blaster.Optimize.OpenBinder) :
    MetaM (Option BinderStep) := do
  let some (thms, n) ← closeAllOverBinders #[p] bs | return none
  if n == 0 then
    -- a lemma left to unify is applied below binders
    let lctx ← getLCtx
    if bs.all (lctx.contains ·.fvar) || !(← whnfR (← inferType p)).isForall then
      return some { thm := p, symm, binders := 0, outside := true }
  return some { thm := thms[0]!, symm, binders := n }

/-- The key of a step below binders: the head and arity of the side it rewrites, `none` when one of
    its binders heads it, and `none` outside when its type is not an equation. -/
private abbrev BinderKey := Option (Option (HeadIndex × Nat))

/-- The steps below binders by the head and arity of the side they rewrite, as `kabstract`
    filters its instances, in `anyHead` those headed by one of their binders, and the type and the
    key of each step. -/
private structure BinderIndex where
  byHead : Std.HashMap (HeadIndex × Nat) (Array Nat) := {}
  anyHead : Array Nat := #[]
  types : Array Expr := #[]
  keys : Array BinderKey := #[]

/-- The index of the steps with these keys and types. -/
private def BinderIndex.ofKeys (keys : Array BinderKey) (types : Array Expr) : BinderIndex := Id.run do
  let mut d : BinderIndex := { types, keys }
  for h : i in [:keys.size] do
    match keys[i] with
    | some (some k) => d := { d with byHead := d.byHead.insert k ((d.byHead.getD k #[]).push i) }
    | some none => d := { d with anyHead := d.anyHead.push i }
    | none => pure ()
  return d

/-- The steps that may rewrite `e`, in stack order. -/
private def BinderIndex.candidates (d : BinderIndex) (e : Expr) : Array Nat :=
  ((d.byHead.getD (e.toHeadIndex, e.headNumArgs) #[]) ++ d.anyHead).qsort (· < ·)

/-- The steps that may rewrite `e` or the application of its head to its first `k` arguments,
    paired with `k`, in stack order. `kabstract` finds a partial application too, e.g. the side
    `dite' True` of a lemma stated by `funext`. -/
private def BinderIndex.prefixCandidates (d : BinderIndex) (e : Expr) : Array (Nat × Nat) :=
  let n := e.headNumArgs
  let byPrefix := (List.range (n + 1)).foldl (init := #[]) fun a k =>
    a ++ (d.byHead.getD (e.toHeadIndex, k) #[]).map (·, k)
  (byPrefix ++ d.anyHead.map (·, n)).qsort (·.1 < ·.1)

/-- The key and the type of the step `b`. -/
private def binderStepKey (cache : IO.Ref CanonCache) (b : BinderStep) :
    MetaM (BinderKey × Expr) := do
  -- the statement in the spelling of the target, which the traversal matches
  let ty ← canonicalForm cache (← inferType b.thm)
  let key ← withNewMCtxDepth do
    let (xs, _, ty) ← forallMetaTelescopeReducing ty
    let some (_, l, r) := (← whnfR ty).eq? | return none
    let l := if b.symm then r else l
    return some <| if xs[:b.binders].toArray.contains l.getAppFn then none
      else some (l.toHeadIndex, l.headNumArgs)
  return (key, ty)

private def indexBinderSteps (cache : IO.Ref CanonCache) (bs : Array BinderStep) :
    MetaM BinderIndex := do
  let ks ← bs.mapM (binderStepKey cache)
  return .ofKeys (ks.map (·.1)) (ks.map (·.2))

/-- `d` once a replaced hypothesis renamed the fvars of the steps `old` into `new`: only the steps
    whose proof changed are indexed again, and the map is built again only if a key changed. -/
private def BinderIndex.reindex (d : BinderIndex) (cache : IO.Ref CanonCache)
    (old new : Array BinderStep) : MetaM BinderIndex := do
  let mut keys := d.keys
  let mut types := d.types
  for h : i in [:new.size] do
    if new[i].thm != old[i]!.thm then
      let (k, t) ← binderStepKey cache new[i]
      keys := keys.set! i k
      types := types.set! i t
  return if keys == d.keys then { d with types } else .ofKeys keys types

/-- Return the positions (number of binders before it) of the Prop domains of `ty` that the rest
    of `ty` does not depend on, when `ty` is the type of a function on proofs.
    Return `#[]` when `ty` is a Prop. -/
private partial def proofDomains (ty : Expr) : MetaM (Array Nat) :=
  go ty 0 #[] false
where
  /-- `k` is the number of binders opened, `ks` the positions found, and `proofs` is `true` once
      a proof binder is met. -/
  go (ty : Expr) (k : Nat) (ks : Array Nat) (proofs : Bool) : MetaM (Array Nat) := do
    let .forallE n d β bi := ty | return ks
    let proof ← isProp d
    let ks := if proof && !β.hasLooseBVars then ks.push k else ks
    withLocalDecl n bi d fun y => do
      let β := β.instantiate1 y
      -- an implication is a hypothesis, rewritten whole
      if proof && !proofs && (← isProp β) then return #[]
      go β (k + 1) ks (proofs || proof)

/-- Return `ty` with its domain after `k` binders replaced by `d`, which may refer to these
    binders as loose bvars. -/
private def setDomainAt (ty d : Expr) : Nat → Expr
  | 0 => ty.updateForallE! d ty.bindingBody!
  | k + 1 => ty.updateForallE! ty.bindingDomain! (setDomainAt ty.bindingBody! d k)

/-- Return the domain of `ty` after `k` binders as a lambda over these binders. -/
private def domainFun (ty : Expr) : Nat → Expr
  | 0 => ty.bindingDomain!
  | k + 1 => .lam ty.bindingName! ty.bindingDomain! (domainFun ty.bindingBody! k) ty.binderInfo

/-- Given `e : l = r`, with `l` and `r` domains of the function type `ty` after its first `k`
    binders `ys`, as lambdas over `ys`, return `r ys` and `e ys : l ys = r ys`, with `ys` as loose
    bvars. -/
private def domainEqAt (ty : Expr) (k : Nat) (r e : Expr) : MetaM (Expr × Expr) :=
  forallBoundedTelescope ty k fun ys _ => do
    let h ← ys.foldlM mkCongrFun e
    return ((r.beta ys).abstract ys, h.abstract ys)

/-- Given `f : src` with `src := (ys : αs) → P ys → β` (`k` the number of `ys`), return
    `fun ys (x : Q ys) => f ys (cast x)`, from `h ys : P ys = Q ys` (`h ys : Q ys = P ys` with
    `symm`). `Q` and `h` have `ys` as loose bvars. -/
private def castFunDomain (f src : Expr) (k : Nat) (Q h : Expr) (symm := false) : MetaM Expr :=
  forallBoundedTelescope src k fun ys rest => do
    -- `whnf`, as the type of an applied cast is a redex
    let .forallE n p _ _ ← whnf rest
      | throwError "blaster: not a function on a proof after {k} binders{indentExpr src}"
    let (q, h) := (Q.instantiateRev ys, h.instantiateRev ys)
    withLocalDeclD n q fun x => do
      let arg := if symm then mkApp4 (mkConst ``Eq.mp [levelZero]) q p h x
        else mkApp4 (mkConst ``Eq.mpr [levelZero]) p q h x
      mkLambdaFVars (ys.push x) (mkApp (f.beta ys) arg)

/-- Given `e := ∀ f : (ys : αs) → P ys → β, b` (`k` the number of `ys`) and `h : P = Q`, with `Q`
    and `h` having `ys` as loose bvars, return `some (e', pf, toOld)` such that:
     - `e'` is `e` with `P` replaced by `Q` in the type of `f` only, and `f` replaced in `b` by
       `toOld` applied to the new binder;
     - `pf : e = e'`;
     - `toOld` casts a function on proofs of `Q` back to a function on proofs of `P`.
    Otherwise `none`. -/
private def moveFunDomain (e : Expr) (k : Nat) (Q h : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let .forallE n d b bi := e | return none
  -- new type of `f`, and old domain `P`
  let some (dNew, P) ← forallBoundedTelescope d k fun ys rest => do
      let .forallE pn p β pbi := rest | return none
      return some (← mkForallFVars ys (.forallE pn (Q.instantiateRev ys) β pbi), p.abstract ys)
    | return none
  -- the closed casts between functions of the two types
  let cast (src Q : Expr) (symm : Bool) : MetaM Expr := withLocalDecl n bi src fun f => do
    mkLambdaFVars #[f] (← castFunDomain f src k Q h symm)
  let toOld ← cast dNew P true
  let toNew ← cast d Q false
  let eNew ← withLocalDecl n bi dNew fun g => do
    mkForallFVars #[g] (b.instantiateBetaRevRange 0 1 #[toOld.beta #[g]])
  let fwd := mkLambda `H .default e (mkLambda n bi dNew (mkApp (mkBVar 1) (mkApp toOld (mkBVar 0))))
  let bwd := mkLambda `H .default eNew (mkLambda n bi d (mkApp (mkBVar 1) (mkApp toNew (mkBVar 0))))
  let pf := mkApp3 (mkConst ``propext) e eNew (mkApp4 (mkConst ``Iff.intro) e eNew fwd bwd)
  return some (eNew, ← mkExpectedTypeHint pf (← mkEq e eNew), toOld)

/-- The traversal of `rewriteBelowBinders`: no lemma or simproc of its own, and an arrow's
    premise is a local, for the premises of the steps. -/
private def binderPassConfig : Simp.Config :=
  { contextual := true, singlePass := true, failIfUnchanged := false, beta := false, eta := false,
    etaStruct := .none, iota := false, proj := false, zeta := false, zetaDelta := false,
    dsimp := false, zetaUnused := false, zetaHave := false, letToHave := false,
    implicitDefEqProofs := false, index := false }

/-- Rewrite `e` with the steps `bs`, in one traversal. At a subterm the steps that match apply
    in stack order, each once, as in a round of the replay. The binders of a step are found by
    matching it, a premise is a hypothesis or an instance. Only steps `allowed` apply. With
    `dependent`, the traversal also rewrites the condition of a `dite'` (see `condition`).
    Returns `e'` and a proof of `e = e'`, `none` when no step applies. -/
private def rewriteBelowBinders (e : Expr) (bs : Array BinderStep) (index : BinderIndex)
    (allowed : Nat → Bool) (dependent := false) : MetaM (Option (Expr × Expr)) := do
  let (r, _) ← Simp.main e (← Simp.mkContext binderPassConfig) (methods := { pre, post })
  return r.proof?.map (r.expr, ·)
where
  /-- The condition of the `dite'` that `e` applies, which the traversal leaves alone since the
      branches bind a hypothesis on it, rewritten on its own. The branches cast their hypothesis
      back to the old condition. -/
  condition (e : Expr) : SimpM (Option Simp.Result) := do
    let n := e.getAppNumArgs
    unless dependent && e.isAppOf ``Blaster.dite' && n ≥ 4 do return none
    let args := e.getAppArgs
    let r ← Simp.simp args[1]!
    let some h := r.proof? | return none
    if r.expr == args[1]! then return none
    let pf ← mkAppM ``Blaster.dite'_congr_cond #[h, args[2]!, args[3]!]
    -- the old branches applied to the casts, which `inferType` beta reduces
    let some (_, _, d) := (← inferType pf).eq? | return none
    let extra := args.extract 4 n
    let eNew := mkAppN d extra
    let pf ← extra.foldlM (init := pf) fun p a => mkCongrFun p a
    return some { expr := eNew, proof? := ← mkExpectedTypeHint pf (← mkEq e eNew) }
  /-- An arrow whose domain or body is not a Prop, which `simpArrow` traverses without entering
      its binder, rewritten with the binder entered, to make it a premise of the steps below. -/
  arrow (e : Expr) : SimpM (Option Simp.Result) := do
    let .forallE n d b bi := e | return none
    if b.hasLooseBVars then return none
    if (← isProp d) && (← isProp b) then return none
    let rd ← Simp.simp d
    let r ← Simp.mkImpCongr e rd { expr := b }
    withLocalDecl n bi rd.expr fun x => Simp.withNewLemmas #[x] do
      let rb ← Simp.simp b
      let some h := rb.proof? | return some r
      let eNew ← mkForallFVars #[x] rb.expr
      return some (← r.mkEqTrans { expr := eNew, proof? := ← mkAppM ``pi_congr #[← mkLambdaFVars #[x] h] })
  /-- A binder domain with a step instance, which the traversal leaves alone, is rewritten first,
      as `rewrite` does, since the steps below were pushed after it. A `∀` is rewritten whole, a
      `fun` with its application, as its own type changes with its domain.
      The domains of a function on proofs are rewritten alone. -/
  pre (e : Expr) : SimpM Simp.Step := do
    -- not visited again, so that steps undoing each other at the condition stop
    if let some r ← condition e then return .continue r
    -- the steps on the arrow itself apply here, as `post` would
    if let some r ← arrow e then
      return .done <| ← match ← post r.expr with
        | .visit r' | .continue (some r') => r.mkEqTrans r'
        | _ => pure r
    -- not visited again either
    if let some r ← domain e then return .continue r
    let ds ← match e with
      | .forallE _ d b _ => pure (if b.hasLooseBVars && !(← isProp d) then #[d] else #[])
      | .app .. => pure (e.getAppArgs.filterMap fun | .lam _ d _ _ => some d | _ => none)
      | _ => pure #[]
    if ds.isEmpty then return .continue
    let subs ← IO.mkRef (#[] : Array Expr)
    for d in ds do
      d.forEach fun x => unless x.hasLooseBVars do subs.modify (·.push x)
    let found := (← subs.get).foldl (init := #[]) fun a x =>
      a ++ ((index.candidates x).filter allowed).map (·, x)
    if found.isEmpty then return .continue
    -- the motive depends on the instance only, not on the step
    let mut motives : Std.HashMap Expr (Option (Expr × Expr)) := {}
    for (i, x) in found.qsort (·.1 < ·.1) do
      -- skip an instance without a motive
      if motives[x]? matches some none then continue
      let some r ← apply i x | continue
      let some pf := r.proof? | continue
      let m ← match motives[x]? with
        | some m => pure m
        | none => motiveOf e x
      motives := motives.insert x m
      let some (eAbst, motive) := m | continue
      let eNew := eAbst.instantiate1 r.expr
      return .visit { expr := eNew, proof? := ← mkExpectedTypeHint (← mkCongrArg motive pf) (← mkEq e eNew) }
    return .continue
  /-- `e` with the instances of `x` abstracted, and the motive that rewrites them, when it is type
      correct and the type of `e` does not depend on `x`. -/
  motiveOf (e x : Expr) : MetaM (Option (Expr × Expr)) := do
    let eAbst ← kabstract e x
    unless eAbst.hasLooseBVars do return none
    let motive := mkLambda `x .default (← inferType x) eAbst
    unless ← isTypeCorrect motive do return none
    -- an equation between the two sides needs a type the instance does not change
    if (← inferType motive).bindingBody!.hasLooseBVars then return none
    return some (eAbst, motive)
  /-- When `e` is a `∀` over a function on proofs, return `e` with each of its domains rewritten
      alone, the steps applied in stack order, each at most once per domain.
      Otherwise `none`.
      NOTE: `pre` does not visit the result again, to stop steps undoing each other. -/
  domain (e : Expr) : SimpM (Option Simp.Result) := do
    let .forallE _ d _ _ := e | return none
    let mut r : Simp.Result := { expr := e }
    for k in ← proofDomains d do
      let mut next := 0
      repeat
        let some (i, eNew, pf) ← domainStep r.expr k next | break
        r ← r.mkEqTrans { expr := eNew, proof? := pf }
        next := i + 1
    return if r.proof?.isSome then some r else none
  /-- Return the first step from `next` on, in stack order, rewriting an instance in the domain
      after `k` binders of the function bound by `e`, with `e` rewritten and a proof of the
      equation. -/
  domainStep (e : Expr) (k next : Nat) : MetaM (Option (Nat × Expr × Expr)) := do
    let some (i, Q, h) ← forallBoundedTelescope e.bindingDomain! k fun ys rest => do
        let p := rest.bindingDomain!
        let subs ← IO.mkRef (#[] : Array Expr)
        p.forEach fun x => unless x.hasLooseBVars do subs.modify (·.push x)
        let found := (← subs.get).foldl (init := #[]) fun a x =>
          a ++ ((index.candidates x).filter fun i => i ≥ next && allowed i).map (·, x)
        for (i, x) in found.qsort (·.1 < ·.1) do
          let some r ← apply i x | continue
          let some pf := r.proof? | continue
          let pAbst ← kabstract p x
          let motive := mkLambda `x .default (← inferType x) pAbst
          unless ← isTypeCorrect motive do continue
          return some (i, (pAbst.instantiate1 r.expr).abstract ys,
            (← mkCongrArg motive pf).abstract ys)
        return none
      | return none
    let some (eNew, pf, _) ← moveFunDomain e k Q h | return none
    return some (i, eNew, pf)
  post (e : Expr) : SimpM Simp.Step := do
    unless (index.prefixCandidates e).any (allowed ·.1) do return .continue
    let mut r : Simp.Result := { expr := e }
    let mut next := 0
    repeat
      let some (i, r') ← firstStep r.expr next | break
      r ← r.mkEqTrans r'
      next := i + 1
    return if r.proof?.isSome then .visit r else .continue
  /-- The first step from `next` on, in stack order, that rewrites `e` or a prefix of its
      application, and its result. -/
  firstStep (e : Expr) (next : Nat) :
      MetaM (Option (Nat × Simp.Result)) := do
    let n := e.headNumArgs
    for (i, k) in (index.prefixCandidates e).filter fun (i, _) => i ≥ next && allowed i do
      let some r ← apply i (e.getBoundedAppFn (n - k)) | continue
      if k == n then return some (i, r)
      let some pf := r.proof? | continue
      let args := e.getAppArgs.extract k n
      let pf ← args.foldlM (init := pf) mkCongrFun
      return some (i, { expr := mkAppN r.expr args, proof? := pf })
    return none
  apply (i : Nat) (e : Expr) : MetaM (Option Simp.Result) := do
    let s := bs[i]!
    let saved ← saveState
    -- the binders of the step are instantiated by matching, as the arguments of its lemma
    let (xs, bis, ty) ← forallMetaTelescopeReducing index.types[i]!
    let some (_, l, r) := (← whnfR ty).eq? | do saved.restore; return none
    let (l, r) := if s.symm then (r, l) else (l, r)
    let binders := xs.extract 0 s.binders
    -- at the transparency of `rewrite` in the replay
    if ← withReducible (isDefEq l e) <&&> nested binders (fixed := true) <&&> premises xs bis <&&>
        nested binders then
      let pf ← instantiateMVars (s.thm.beta xs)
      -- a step left with a metavariable or ill-typed is not applied
      if ← pure !pf.hasMVar <&&> wellTypedStep pf then
        return some { expr := ← instantiateMVars r, proof? := ← if s.symm then mkEqSymm pf else pure pf }
    saved.restore
    return none
  /-- Return `true` only when matching assigned each binder in `xs` that is not a proof to a local
      of the context, in the order of `xs` (e.g., not to two swapped locals).
      A local applied to casts of its proof arguments is accepted when `isDefEq` sees through the
      casts. When `fixed` is set, only the binders whose value and type have no metavariable are
      checked (a necessary condition, checked before `premises`). -/
  nested (xs : Array Expr) (fixed := false) : MetaM Bool := do
    let lctx ← getLCtx
    let mut last : Option Nat := none
    for x in xs do
      let v ← instantiateMVars x
      if fixed then
        if v.hasMVar || (← instantiateMVars (← inferType x)).hasMVar then continue
      if ← isProof x then continue
      let some d := (← lambdaTelescope v fun _ b => pure b.getAppFn).fvarId?.bind lctx.find?
        | return false
      -- NOTE: not `v.isFVar || (← isDefEq ..)`, as the `←` is evaluated before the `||`
      unless v.isFVar do
        unless ← isDefEq v d.toExpr do return false
      if last.any (· ≥ d.index) then return false
      last := some d.index
    return true
  /-- The arguments of the step's lemma that matching left open: an instance, or a premise.
      NOTE: last first, as a premise fixes the binders its type depends on. -/
  premises (xs : Array Expr) (bis : Array BinderInfo) : MetaM Bool := do
    for k in (List.range xs.size).reverse do
      let x := xs[k]!
      if ← x.mvarId!.isAssigned then continue
      let ty ← instantiateMVars (← inferType x)
      let v? ← if bis[k]!.isInstImplicit then synthInstance? ty
        else if ← isProp ty then pure ((← findLocalDeclWithType? ty).map mkFVar)
        else pure none
      let some v := v? | return false
      x.mvarId!.assign v
    return true

/-- Return `true` when the rest of the telescope `t` depends on one of its binders that is a proof
    or a function on proofs. -/
private partial def dependentBinder (t : Expr) : MetaM Bool := do
  let .forallE n d b bi := t | return false
  if b.hasLooseBVar 0 then
    if (← isPropQuick d) != .false then return true
    unless (← proofDomains d).isEmpty do return true
  withLocalDecl n bi d fun x => dependentBinder (b.instantiate1 x)

/-- Whether `e` may have a position the rest of the term depends on, where `kabstract` cannot
    rewrite: the condition of a `dite'`, or the domain of a `∀` over a proof or a function on
    proofs its body uses. -/
private def hasDependentPosition (e : Expr) : MetaM Bool := do
  let found ← IO.mkRef false
  forEachExpr' e fun s => do
    if ← found.get then return false
    if ← dependentBinder s <||> pure (s.isAppOfArity ``Blaster.dite' 4) then found.set true
    return !(← found.get)
  found.get

/-- Type to describe how the replay rewrote an intro'd binder. The lemma arguments of its
    equations are metavariables assigned by the replay. -/
inductive BinderEq where
  /-- rewritten whole, by a proof of `type = finalType` -/
  | whole (eq : Expr)
  /-- for a function on proofs, its domains rewritten alone: one entry per rewrite, in the order
      of the rewrites, with the position of the domain and a proof that the domain before the
      rewrite equals the domain after, both as lambdas over the binders before it.
      NOTE: entries are never merged, as `toFinal` casts in that order -/
  | domains (eqs : Array (Nat × Expr))
  deriving Inhabited

/-- Return `e` with `f` applied to its equations. -/
private def BinderEq.mapM {m} [Monad m] (f : Expr → m Expr) : BinderEq → m BinderEq
  | .whole e => return .whole (← f e)
  | .domains eqs => return .domains (← eqs.mapM fun (k, e) => return (k, ← f e))

/-- `BinderEq.mapM` with a pure `f`. -/
private def BinderEq.map (f : Expr → Expr) (e : BinderEq) : BinderEq := Id.run (e.mapM f)

/-- How the replay left one intro'd binder. Its terms are in the context of the replayed goal. -/
structure ReplayedBinder where
  /-- The fvar and type of the binder before the replay rewrote it, up to unfolding. -/
  fvar : FVarId
  type : Expr
  /-- The fvar and type the replay left it with. -/
  final : FVarId
  finalType : Expr
  /-- How the replay rewrote the binder, when it did. -/
  eq? : Option BinderEq
  deriving Inhabited

/-- Return the value of a binder as left by the replay, given its value `v` before the replay:
     - `v` cast by the equation, when rewritten whole;
     - `v` applied to its arguments cast back, for a function on proofs. -/
private def BinderEq.toFinal (e : BinderEq) (v : Expr) : MetaM Expr := do
  match e with
  | .whole e => mkEqMP e v
  | .domains eqs => eqs.foldlM (init := v) fun v (k, h) => do
    let some (_, _, q) := (← inferType h).eq? | throwError "blaster: not an equation{indentExpr h}"
    let src ← inferType v
    let (q, h) ← domainEqAt src k q h
    castFunDomain v src k q h

/-- Return the value of a binder before the replay, given its value `z` as left by the replay.
    Throw an error for a function on proofs, which is never cast back. -/
private def BinderEq.ofFinal (e : BinderEq) (z : Expr) : MetaM Expr := do
  let .whole e := e | throwError "blaster: a function on proofs cast back{indentExpr z}"
  mkEqMPR e z

/-- Replace the local `f` of `g`, a function on proofs, by one on proofs of `Q` in its domain
    after `k` binders, given `h : P = Q` (both with these binders as loose bvars).
    Return the new local, goal and renaming of the locals after `f`, and the value of `f` from the
    new local (i.e., the cast back seen by the locals after it). -/
private def replaceFunDomain (g : MVarId) (f : FVarId) (k : Nat) (Q h : Expr) :
    MetaM (AssertAfterResult × Expr) := do
  let (xs, g) ← g.revertAfter f
  let (_, g) ← g.revert #[f]
  let some (t, pf, toOld) ← g.withContext do
      moveFunDomain (← instantiateMVars (← g.getType)) k Q h
    | throwError "blaster: not a function on a proof{indentExpr (mkFVar f)}"
  let (f', g) ← (← g.replaceTargetEq t pf).intro1P
  let (ys, g) ← g.introNP xs.size
  let subst := (xs.zip ys).foldl (init := {}) fun s (x, y) => s.insert x (mkFVar y)
  return ({ fvarId := f', mvarId := g, subst }, toOld.beta #[mkFVar f'])

/-- Return `e` with the fvars `fs` replaced by `vs`, beta-reducing the redexes created
    (e.g., when a value is a `fun`). -/
private def replaceFVarsBeta (e : Expr) (fs vs : Array Expr) : Expr :=
  (e.abstract fs).instantiateBetaRevRange 0 fs.size vs

/-- Type of the key of a `.resolve` or `.eta` step, matched by the replay against each application
    of its function. It holds what the optimizer's decision reads: the class parameters, the
    instance and the number of arguments.
    NOTE: a local `[LawfulBEq _]` instance the decision may also read is not part of the key,
    so an application kept under it may still be resolved (reconstruction gap). -/
private structure ResolveKey where
  /-- class parameters and instance (for `.eta`, after the leading arguments of the head, if any),
      closed over `binders` binders -/
  params : Array Expr
  /-- number of binders `params` are closed over -/
  binders : Nat
  /-- number of arguments of the application -/
  arity : Nat
  deriving Inhabited, BEq

/-- Return the key of a `.resolve` or `.eta` step with parameters `ps`, pushed below `bs`
    (innermost first), for an application with `arity` arguments.
    Return `none` when `ps` contains an fvar the replay cannot map or an optimizer metavariable,
    i.e., the step matches no application.
    Assume that the current local context is the one of the goal. -/
private def closeResolveKey (ps : Array Expr) (arity : Nat)
    (bs : List Blaster.Optimize.OpenBinder) : MetaM (Option ResolveKey) := do
  let some (cs, n) ← closeAllOverBinders ps bs | return none
  if cs.any (·.hasMVar) then return none
  return some { params := cs, binders := n, arity }

/-- Return `true` only when the application `x` matches the key `k`, i.e.:
     - `x` has `k.arity` arguments;
     - the first arguments of `x` are defeq to `k.params` (reducible and instances transparency);
     - each binder of `k` is left unassigned or is matched by an fvar not in `lctx`.
-/
private def resolveArgsMatch (lctx : LocalContext) (k : ResolveKey) (x : Expr) : MetaM Bool := do
  if x.getAppNumArgs != k.arity then return false
  withNewMCtxDepth do
    let some p₀ := k.params[0]? | return true
    let (ms, _, _) ← lambdaMetaTelescope p₀ (some k.binders)
    for h : i in [:k.params.size] do
      let a := x.getArg! i
      let p := k.params[i].beta ms
      unless a == p do
        unless ← withReducibleAndInstances (isDefEq a p) do return false
    ms.allM fun m => do
      let v ← instantiateMVars m
      return v.isMVar || (v.isFVar && !lctx.contains v.fvarId!)

/-- Type to index the keys of the `.resolve` and `.eta` steps of a step list:
     - `keys[i]` is the key of the `i`-th step (`none` for any other step);
     - `byFun` holds the distinct keys of the `.resolve` steps for each function. -/
private structure ResolveIndex where
  keys : Array (Option ResolveKey) := #[]
  byFun : Std.HashMap Name (Array ResolveKey) := {}

/-- Return `steps` with their `ResolveIndex`.
    When `keepFirst` is set, the following steps are dropped:
     - a `.resolve` step with the key of an earlier one;
     - an `.eta` step with the head and key of an earlier one.
    Otherwise every step is kept, to preserve the step indices. -/
private def indexResolveSteps (steps : Array Blaster.Optimize.ProofStep) (keepFirst := false) :
    MetaM (Array Blaster.Optimize.ProofStep × ResolveIndex) := do
  let mut idx : ResolveIndex := {}
  let mut kept := #[]
  -- keys of the `.eta` steps for each head
  let mut etas : Std.HashMap Expr (Array ResolveKey) := {}
  -- `true` when `key?` is already in `ks`, and `ks` extended with `key?`
  let note (ks : Array ResolveKey) (key? : Option ResolveKey) : Bool × Array ResolveKey :=
    match key? with
    | some k => if ks.contains k then (true, ks) else (false, ks.push k)
    | none => (false, ks)
  for s in steps do
    match s with
    | .eta f ps n bs =>
      let key? ← closeResolveKey ps n bs
      let (seen, ks) := note (etas.getD f #[]) key?
      if seen && keepFirst then continue
      etas := etas.insert f ks
      idx := { idx with keys := idx.keys.push key? }
      kept := kept.push s
    | .resolve f ps n bs =>
      let key? ← closeResolveKey ps n bs
      let (seen, ks) := note (idx.byFun.getD f #[]) key?
      if seen && keepFirst then continue
      idx := { idx with byFun := idx.byFun.insert f ks, keys := idx.keys.push key? }
      kept := kept.push s
    | _ =>
      idx := { idx with keys := idx.keys.push none }
      kept := kept.push s
  return (kept, idx)

/-- Type to cache the instance resolutions performed during the replay. -/
private structure ResolveCache where
  /-- result of `unfoldProjInst?` for each class function applied to its class parameters and
      instance -/
  fns : Std.HashMap Expr (Option Expr) := {}
  /-- resolution of each application (`none` when left unchanged) -/
  apps : Std.HashMap Expr (Option Expr) := {}

/-- Return the resolution of the application `x` matched by a step of `index`, where `k` is the
    number of arguments read by `unfoldProjInst?` (the instance being the last one).
    The result is resolved again while a step of `index` matches it and no application repeats.
    `lctx` is the local context of the goal and `resolved` caches the `unfoldProjInst?` results. -/
private def resolveApp (resolved : IO.Ref ResolveCache) (index : ResolveIndex)
    (lctx : LocalContext) (x : Expr) (k : Nat) : MetaM Expr := do
  let unfold (x : Expr) (k : Nat) : MetaM (Option Expr) := do
    let fn := x.getBoundedAppFn (x.getAppNumArgs - k)
    let r? ← match (← resolved.get).fns[fn]? with
      | some r? => pure r?
      | none => do
        let r? ← unfoldProjInst? fn
        resolved.modify fun c => { c with fns := c.fns.insert fn r? }
        pure r?
    return r?.map fun r => (mkAppN r (x.getAppArgs.extract k x.getAppNumArgs)).headBeta
  -- number of parameters in the key of a step matching `x`
  let stepMatch? (x : Expr) : MetaM (Option Nat) := do
    let .const f _ := x.getAppFn | return none
    for k in index.byFun.getD f #[] do
      if ← resolveArgsMatch lctx k x then return some k.params.size
    return none
  let mut r := x
  let mut k := k
  let mut seen : Std.HashSet Expr := {}
  repeat
    seen := seen.insert r
    let some r' ← unfold r k | break
    r := r'
    if seen.contains r then break
    let some k' ← stepMatch? r | break
    k := k'
  return r

/-- Return `steps` and their index `idx` without the `.resolve` steps whose key is folded back by
    `canonicalForm`, i.e., the resolution of the generic application of the key (its function
    applied to its parameters and to fresh locals up to its arity) has the same canonical form.
    E.g., `+` on `Int` resolved to `Int.add` is spelled back as `+`.
    NOTE: each key is decided by resolving with all the keys, while the replay only resolves
    with the kept ones. -/
private def dropFoldedResolveSteps (cache : IO.Ref CanonCache) (resolved : IO.Ref ResolveCache)
    (steps : Array Blaster.Optimize.ProofStep) (idx : ResolveIndex) :
    MetaM (Array Blaster.Optimize.ProofStep × ResolveIndex) := do
  let lctx ← getLCtx
  let folds (f : Name) (k : ResolveKey) : MetaM Bool := withNewMCtxDepth do
    let some p₀ := k.params[0]? | return false
    lambdaBoundedTelescope p₀ k.binders fun xs _ => do
      let ps := k.params.map (·.beta xs)
      -- universe levels of `f` inferred from its parameters
      let fc ← mkConstWithFreshMVarLevels f
      let (ms, _, _) ← forallMetaBoundedTelescope (← inferType fc) ps.size
      unless ← (ms.zip ps).allM fun (m, p) => isDefEq m p do return false
      let fp ← instantiateMVars (mkAppN fc ps)
      if fp.hasMVar then return false
      forallBoundedTelescope (← inferType fp) (k.arity - ps.size) fun ys _ => do
        if ps.size + ys.size != k.arity then return false
        let x := mkAppN fp ys
        let r ← resolveApp resolved idx lctx x ps.size
        -- compared in canonical form, as are the target and the hypotheses
        return r == x || (← canonicalForm cache r) == (← canonicalForm cache x)
  let mut byFun := idx.byFun
  for (f, ks) in idx.byFun do
    let ks' ← ks.filterM fun k => return !(← folds f k)
    byFun := if ks'.isEmpty then byFun.erase f else byFun.insert f ks'
  let mut kept := #[]
  let mut keys := #[]
  for s in steps, key? in idx.keys do
    if let (.resolve f .., some k) := (s, key?) then
      unless (byFun.getD f #[]).contains k do continue
    kept := kept.push s
    keys := keys.push key?
  return (kept, { keys, byFun })

/-- Return `e` after the step `s`, when `s` is one of:
     - `.unfold n`: delta-expand `n`;
     - `.resolve`: resolve each application matching the key `key?` with `resolveApp`;
     - `.eta f`: eta-expand each application of `f` matching the key `key?`.
    Otherwise `none`.
    `resolved` caches each resolution.
    NOTE: the result is expected to be put in canonical form by the caller.
    NOTE: an eta-expanded application has more arguments than the key, so `.eta` applies only
    once. -/
private def unfoldStep? (resolved : IO.Ref ResolveCache) (index : ResolveIndex)
    (s : Blaster.Optimize.ProofStep) (key? : Option ResolveKey) (e : Expr) :
    MetaM (Option Expr) := do
  match s with
  | .unfold n => return some (← deltaExpand e (· == n))
  | .resolve f .. =>
    let some key := key? | return some e
    let lctx ← getLCtx
    let resolve (x : Expr) : MetaM (Option Expr) := do
      if let some x' := (← resolved.get).apps[x]? then return x'
      let r ← resolveApp resolved index lctx x key.params.size
      let x' := if r == x then none else some r
      resolved.modify fun c => { c with apps := c.apps.insert x x' }
      return x'
    let changed ← IO.mkRef false
    let e' ← Meta.transform e (pre := fun x => do
      unless x.isAppOf f do return .continue
      unless ← resolveArgsMatch lctx key x do return .continue
      let some x' ← resolve x | return .continue
      changed.set true
      return .continue x')
    return some (if ← changed.get then e' else e)
  | .eta f .. =>
    let some key := key? | return some e
    let lctx ← getLCtx
    let changed ← IO.mkRef false
    -- NOTE: `transform` does not visit a partial application that is the function of a longer one
    let e' ← Meta.transform e (pre := fun x => do
      unless x.getAppFn == f do return .continue
      unless ← resolveArgsMatch lctx key x do return .continue
      let x' ← forallTelescope (← inferType x) fun ys _ => mkLambdaFVars ys (mkAppN x ys)
      if x' == x then return .continue
      changed.set true
      return .continue x')
    return some (if ← changed.get then e' else e)
  | _ => return none

/-- Rewrite the intro'd Prop hypotheses with the recorded steps, so they reach the
    optimizer normal form that hypothesis-driven steps expect. `binders` records how each was
    left so far. With `dependent`, the traversal of every rewrite step rewrites those with a
    position `kabstract` cannot rewrite, as on the target once its rounds stall (see
    `replaySteps`), and not `kabstract`.
    The domains of a function on proofs are rewritten alone.
    Returns the new goal, the steps and the rewrite steps `all` with the replaced hypothesis fvars
    renamed, the `ResolveIndex` of the steps, how each binder was left, and whether one is left
    with a dependent position. -/
private def rewriteHypotheses (goal : MVarId) (steps : Array Blaster.Optimize.ProofStep)
    (all : Array BinderStep) (binders : Array ReplayedBinder) (dependent : Bool)
    (cache : IO.Ref CanonCache) (resolved : IO.Ref ResolveCache) (rindex : ResolveIndex) :
    MetaM (MVarId × Array Blaster.Optimize.ProofStep × ResolveIndex × Array BinderStep ×
      Array ReplayedBinder × Bool) := do
  let mut g := goal
  let mut steps := steps
  let mut rindex := rindex
  let mut all := all
  -- whether a step is below binders, which the traversal applies anywhere
  let below := all.any (!·.outside)
  -- the index of `all`, built when a traversal first runs
  let mut index? : Option BinderIndex := none
  let mut binders := binders
  let mut hs := binders.map (·.final)
  let mut pending := false
  for i in [:binders.size] do
    let b := binders[i]!
    let mut h := hs[i]!
    let full ← g.withContext do instantiateMVars (← h.getType)
    let ks ← g.withContext (proofDomains full)
    let fvar := if b.eq?.isSome then b.fvar else h
    -- a function on proofs has one part per domain, each rewritten alone; any other type is a
    -- single part, rewritten whole
    let whole := match b.eq? with
      | some (.whole _) => true
      | some (.domains _) => false
      | none => ks.isEmpty
    let mut wholeEq? := match b.eq? with
      | some (.whole e) => some e
      | _ => none
    let mut eqs := match b.eq? with
      | some (.domains eqs) => eqs
      | _ => #[]
    -- positions of the proof domains in the current type
    let mut domains := ks
    let mut parts := if whole then #[none] else ks.map some
    let mut next := 0
    while hn : next < parts.size do
      let k? := parts[next]
      next := next + 1
      if let some k := k? then
        unless domains.contains k do continue
      let cur ← g.withContext do instantiateMVars (← h.getType)
      -- a domain is rewritten as a lambda over the binders before it
      let part (t : Expr) := k?.elim t (domainFun t)
      -- `cur` with the domain of the part replaced by `d` applied to the binders before it
      let withDomain (d : Expr) := k?.elim d fun k =>
        setDomainAt cur (d.beta ((Array.range k).reverse.map mkBVar)) k
      let mut ty := part cur
      let start := if wholeEq?.isSome then b.type else ty
      -- the type the steps below binders last left as it was, which they would leave again
      let mut idle : Option Expr := none
      -- with `dependent`, a part `kabstract` rewrites throughout is left as the rounds before
      unless ← g.withContext ((pure k?.isSome <||> isProp ty) <&&>
          (pure !dependent <||> hasDependentPosition ty)) do
        continue
      -- a round is a function of the type, so a type a round already started from means steps
      -- undoing each other, which would loop
      let mut seen : Std.HashSet Expr := {}
      let mut changed := true
      while changed do
        if seen.contains ty then break
        seen := seen.insert ty
        let roundStart := ty
        -- index into the current `steps`, whose proofs are renamed after each replacement, and
        -- `steps.size` for the steps below binders, applied together, or every rewrite step
        -- when `dependent`
        for j in [:steps.size + 1] do
          -- as on the target, so that a hypothesis and the target unfold alike
          if let some s := steps[j]? then
            let some ty' ← g.withContext
                (unfoldStep? resolved rindex s rindex.keys[j]?.join ty)
              | pure ()
            if ty' != ty then
              let ty' ← g.withContext (canonicalForm cache ty')
              if ty' != ty then
                -- definitional, so the hypothesis keeps its fvar
                g ← g.replaceLocalDeclDefEq h (withDomain ty')
                ty := ty'
          -- a step built from this hypothesis or a later one cannot have normalized it
          let later (p : Expr) := p.hasAnyFVar (hs.extract i hs.size).contains
          let mut rw? : Option (Expr × Expr) := none
          if j == steps.size && (dependent || below && idle != some ty) then
            let index ← match index? with
              | some i => pure i
              | none => g.withContext (indexBinderSteps cache all)
            index? := some index
            rw? ← g.withContext (rewriteBelowBinders ty all index
              (fun k => (dependent || !all[k]!.outside) && !later all[k]!.thm) dependent)
            if rw?.isNone then idle := some ty
          if let some (.rewrite heq symm _) := steps[j]? then
            unless dependent || later heq do
              -- a step that does not match is skipped
              try
                let r ← g.rewrite ty (← g.withContext (withCanonicalType cache heq)) symm
                checkHypStep g heq
                rw? := some (r.eNew, r.eqProof)
              catch _ => pure ()
          if let some (eNew, eqProof) := rw? then
            -- in the replay spelling, which the term a step inserts may leave around it, e.g. a
            -- Nat numeral substituted under `Int.ofNat`
            let eNew ← g.withContext (canonicalForm cache eNew)
            -- `eqProof` proves `ty = eNew` up to the spelling of `eNew`
            -- the replacement, and the value of the old local in terms of the new one
            let (res, v) ← match k? with
              | some k => do
                eqs := eqs.push (k, eqProof)
                let (q, h') ← g.withContext (domainEqAt cur k eNew eqProof)
                replaceFunDomain g h k q h'
              | none => do
                wholeEq? := some <| match wholeEq? with
                  | none => eqProof
                  | some e =>
                    mkApp6 (mkConst ``Eq.trans [levelOne]) (mkSort 0) start ty eNew e eqProof
                let res ← g.replaceLocalDecl h eNew eqProof
                pure (res,
                  mkApp4 (mkConst ``Eq.mpr [levelZero]) ty eNew eqProof (mkFVar res.fvarId))
            -- the replaced hypothesis and every later local got fresh fvars
            let s := res.subst.insert h (mkFVar res.fvarId)
            let renamed (e : Expr) := e.hasAnyFVar s.contains
            let rekey := steps.any fun
              | .resolve _ ps _ bs | .eta _ ps _ bs => ps.any renamed || bs.any (renamed ·.type)
              | _ => false
            steps := steps.map fun
              | .rewrite proof symm _ => .rewrite (s.apply proof) symm
              | .exact proof => .exact (s.apply proof)
              | .resolve f ps n bs =>
                .resolve f (ps.map s.apply) n (bs.map fun b => { b with type := s.apply b.type })
              | .eta f ps n bs =>
                .eta (s.apply f) (ps.map s.apply) n
                  (bs.map fun b => { b with type := s.apply b.type })
              | s => s
            let old := all
            all := all.map fun b => { b with thm := s.apply b.thm }
            index? ← res.mvarId.withContext (index?.mapM (·.reindex cache old all))
            hs := hs.map fun f => (s.get f).fvarId!
            -- NOTE: without `keepFirst`, as `j` indexes `steps`
            if rekey then
              rindex := (← res.mvarId.withContext (indexResolveSteps steps)).2
            -- the records of the later binders already rewritten follow the renaming, with the
            -- old local replaced by its value `v`
            let (fs, vs) := res.subst.map.foldl (init := (#[mkFVar h], #[v]))
              fun (fs, vs) x y => (fs.push (mkFVar x), vs.push y)
            let move (e : Expr) := replaceFVarsBeta e fs vs
            binders := binders.mapIdx fun k b => if k ≤ i || b.eq?.isNone then b else { b with
              fvar := (s.get b.fvar).fvarId!, type := move b.type
              final := (s.get b.final).fvarId!, finalType := move b.finalType
              eq? := b.eq?.map (·.map move) }
            g := res.mvarId
            h := res.fvarId
            ty := eNew
        -- NOTE: a change is a different canonical form, as for the target
        changed := ty != roundStart
      if !pending then pending ← g.withContext (hasDependentPosition ty)
      -- a domain becomes a part when the rest stops depending on it (e.g., `h = h` rewritten to `True`)
      if k?.isSome then
        domains ← g.withContext do proofDomains (← instantiateMVars (← h.getType))
        for k in domains do
          unless parts.contains (some k) do parts := parts.push (some k)
    let eq? := if whole then wholeEq?.map .whole
      else if eqs.isEmpty then none else some (.domains eqs)
    let type := if b.eq?.isSome then b.type else full
    let finalType ← g.withContext do instantiateMVars (← h.getType)
    binders := binders.set! i { fvar, type, final := h, finalType, eq? }
  return (g, steps, rindex, all, binders, pending)

/-- Rewrite the hypotheses, then apply the steps to the target until none applies, it is
    reflexive, or a round would start again from a target already seen, those below binders once
    per round, together in one traversal of the rewrite steps `all` (in stack order, each as a
    `BinderStep`). Steps that don't match are skipped. A round that changes nothing leaves the
    target open, unless it or a hypothesis has a position `kabstract` cannot rewrite (see
    `hasDependentPosition`). From then on the hypotheses with such a position and the target are
    rewritten with the traversal of every rewrite step, which reaches that position, and no longer
    with `kabstract`, until a round changes nothing. The hypotheses wait for that stall, so that a
    step closing the target with one of them finds both alike. With `records`, a target left
    reflexive before it, which the caller closes, still gets them rewritten, for their records. -/
private def replaySteps (goal : MVarId) (steps : Array Blaster.Optimize.ProofStep)
    (all : Array BinderStep) (hyps : Array FVarId) (cache : IO.Ref CanonCache)
    (resolved : IO.Ref ResolveCache) (rindex : ResolveIndex) (records : Bool) :
    MetaM (MVarId × Array ReplayedBinder) := do
  let binders ← goal.withContext <| hyps.mapM fun h => do
    let ty ← instantiateMVars (← h.getType)
    return { fvar := h, type := ty, final := h, finalType := ty, eq? := none }
  -- whether a hypothesis waits for the stall, at a position `kabstract` cannot rewrite
  let (goal, steps, rindex, all, binders, pending) ←
    rewriteHypotheses goal steps all binders false cache resolved rindex
  let mut steps := steps
  let mut rindex := rindex
  let mut all := all
  let mut binders := binders
  /- trace[Optimize.expr] "proofStack ({steps.size} steps):" -/
  /- let mut idx : Nat := 0 -/
  /- for step in steps do -/
  /-   match step with -/
  /-   | .rewrite heq symm => -/
  /-     let ty ← inferType heq -/
  /-     trace[Optimize.expr] "  [{idx}] rewrite{if symm then " (symm)" else ""}: {ty}" -/
  /-   | .exact proof => -/
  /-     let ty ← inferType proof -/
  /-     trace[Optimize.expr] "  [{idx}] exact: {ty}" -/
  /-   idx := idx + 1 -/
  let mut g := goal
  /- trace[Optimize.expr] "initial goal: {← g.getType}" -/
  -- whether a step is below binders, which the traversal applies anywhere
  let below := all.any (!·.outside)
  -- the index of `all`, built when a traversal first runs
  let mut index? : Option BinderIndex := none
  -- the target the steps below binders last left as it was, which they would leave again
  let mut idle : Option Expr := none
  -- a target a step left reflexive is closed by `refl`, before a later step rewrites it again
  let reflexive (g : MVarId) : MetaM Bool := do
    return (← instantiateMVars (← g.getType)).eq?.any fun (_, l, r) => l == r
  -- as on the hypotheses, a target a round already started from means steps undoing each other
  let mut seen : Std.HashSet Expr := {}
  -- whether the rounds stalled, so that the traversal rewrites, not `kabstract`
  let mut stalled := false
  let mut changed := true
  while changed do
    let t ← g.getType
    if seen.contains t then break
    seen := seen.insert t
    changed := false
    for hj : j in [:steps.size] do
      let step := steps[j]
      if ← reflexive g then break
      match step with
      | .rewrite heq symm _ =>
        if stalled then continue
        try
          let t ← g.getType
          let r ← g.rewrite t (← g.withContext (withCanonicalType cache heq)) symm
          checkHypStep g heq
          -- in the replay spelling, as on the hypotheses
          g ← g.replaceTargetEq (← g.withContext (canonicalForm cache r.eNew)) r.eqProof
          /- trace[Optimize.expr] "  applied rewrite → {← g.getType}" -/
        catch _ => pure ()
      | .exact proof =>
        let s ← saveState
        try
          -- the target is in the replay spelling and the statement is compared with it at
          -- reducible-and-instances transparency, so a recursive target is not unfolded; the
          -- `.exact` emitters give statements in that spelling up to this transparency
          -- the proof's extra binders are the ones the replay introduced, found by assumption
          let closed ← g.withContext do withReducibleAndInstances do
            let pt ← inferType proof
            let target ← g.getType
            -- as `MVarId.apply`, the fewest binders whose conclusion matches the target, at the replay's transparency
            for k in [:(← forallTelescopeReducing pt fun xs _ => pure xs.size) + 1] do
              let (xs, _, body) ← forallMetaBoundedTelescope pt k
              unless ← isDefEq body target do continue
              checkHypStep g proof
              g.assign (mkAppN proof xs)
              -- last first, so a premise fixes the binders its type depends on
              for x in xs.reverse do
                unless ← x.mvarId!.isAssigned do x.mvarId!.assumption
              return !(← instantiateMVars (mkMVar g)).hasMVar
            return false
          if closed then
            /- trace[Optimize.expr] "  applied exact, goal closed" -/
            return (g, binders)
          s.restore
        catch _ => s.restore
      | s =>
        let t ← g.getType
        let some t' ← g.withContext
            (unfoldStep? resolved rindex s rindex.keys[j]?.join t)
          | pure ()
        if t' != t then
          -- the unfolded body is user code, put in the replay spelling
          let t' ← g.withContext (canonicalForm cache t')
          if t' != t then g ← g.replaceTargetDefEq t'
    -- NOTE: a change is a different canonical form, otherwise steps undoing each other would loop
    changed := (← g.getType) != t
    if ← reflexive g then
      -- the hypotheses waiting for the stall are rewritten all the same, for their records
      if records && pending && !stalled then
        let (g', _, _, _, binders', _) ←
          rewriteHypotheses g steps all binders true cache resolved rindex
        return (g', binders')
      return (g, binders)
    -- the steps below binders, together in one traversal of the target
    let t ← g.getType
    if !stalled && below && idle != some t then
      let index ← match index? with
        | some i => pure i
        | none => g.withContext (indexBinderSteps cache all)
      index? := some index
      if let some (eNew, eqProof) ← g.withContext (rewriteBelowBinders t all index (!all[·]!.outside)) then
        g ← g.replaceTargetEq (← g.withContext (canonicalForm cache eNew)) eqProof
      if (← g.getType) != t then changed := true else idle := some t
    unless changed do
      unless stalled do
        unless ← pure pending <||> g.withContext (do hasDependentPosition (← g.getType)) do break
        stalled := true
        let (g', steps', rindex', all', binders', _) ←
          rewriteHypotheses g steps all binders true cache resolved rindex
        index? ← g'.withContext (index?.mapM (·.reindex cache all all'))
        if g' != g then
          changed := true
          -- the hypotheses changed, so a target already seen starts a round again
          seen := {}
        g := g'
        steps := steps'
        rindex := rindex'
        all := all'
        binders := binders'
      let t ← g.getType
      let index ← match index? with
        | some i => pure i
        | none => g.withContext (indexBinderSteps cache all)
      index? := some index
      if let some (eNew, eqProof) ← g.withContext (rewriteBelowBinders t all index (fun _ => true) true) then
        g ← g.replaceTargetEq (← g.withContext (canonicalForm cache eNew)) eqProof
        if ← reflexive g then return (g, binders)
        if (← g.getType) != t then changed := true
  /- trace[Optimize.expr] "final goal: {← g.getType}" -/
  -- the target may have been reduced to a hypothesis
  unless ← g.isAssigned do
    try g.assumption catch _ => pure ()
  return (g, binders)

/-- `true` iff `g` is assigned, `True` (then closed) or closed by `refl`. -/
private def closeTrivially (g : MVarId) : MetaM Bool := do
  if ← g.isAssigned then return true
  if (← instantiateMVars (← g.getType)).isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return true
  try g.refl; return true catch _ => return false

/-- Apply recorded proof stack rewrites to a goal.
    `hyps` are the intro'd binders, rewritten first (see `rewriteHypotheses`).
    Returns the goal left and how the replay left each of `hyps`, which a caller reading it asks
    with `records` (see `replaySteps`). -/
def applyProofStack (goal : MVarId) (steps : Array Blaster.Optimize.ProofStep)
    (hyps : Array FVarId := #[]) (records := false) : MetaM (MVarId × Array ReplayedBinder) := do
  -- the hypotheses, the target and the steps are put once in one spelling
  let cache ← IO.mkRef {}
  let goal ← hyps.foldlM (init := goal) fun g h => g.withContext do
    let ty ← instantiateMVars (← h.getType)
    let ty' ← canonicalForm cache ty
    if ty' != ty then g.replaceLocalDeclDefEq h ty' else pure g
  let goal ← goal.withContext do
    let t ← instantiateMVars (← goal.getType)
    let t' ← canonicalForm cache t
    if t' != t then goal.replaceTargetDefEq t' else pure goal
  let (steps, all) ← goal.withContext do
    let canonBinders (bs : List Blaster.Optimize.OpenBinder) :=
      bs.mapM fun b => return { b with type := ← canonicalForm cache b.type }
    let mut plain : Array Blaster.Optimize.ProofStep := #[]
    let mut all := #[]
    for s in steps do
      match s with
      | .rewrite proof symm bs =>
        let proof ← canonicalForm cache proof
        let bs ← canonBinders bs
        let b? ← closeOverBinders proof symm bs
        -- `kabstract` applies a step out of binders, and one the replay cannot map fails there
        -- as before
        unless b?.any (!·.outside) do plain := plain.push (.rewrite proof symm)
        if let some b := b? then all := all.push b
      | .exact proof => plain := plain.push (.exact (← canonicalForm cache proof))
      | .resolve f ps n bs =>
        plain := plain.push (.resolve f (← ps.mapM (canonicalForm cache)) n (← canonBinders bs))
      | .eta f ps n bs =>
        -- the canonical head may be an operator applied to leading arguments, prepended to `ps`
        let c ← canonicalForm cache f
        let ps := c.getAppArgs ++ (← ps.mapM (canonicalForm cache))
        plain := plain.push (.eta c.getAppFn ps (c.getAppNumArgs + n) (← canonBinders bs))
      | s => plain := plain.push s
    return (plain, all)
  let resolved ← IO.mkRef {}
  let (steps, rindex) ← goal.withContext do
    let (steps, idx) ← indexResolveSteps steps (keepFirst := true)
    dropFoldedResolveSteps cache resolved steps idx
  replaySteps goal steps all hyps cache resolved rindex records

/-- Custom sorry for Blaster to differentiate
    between SMT-verified goals and regular `sorry`.-/
private axiom blasterProven : ∀ {α : Sort u}, α

private def blasterAdmit (mvarId : MVarId) : MetaM Unit :=
  mvarId.withContext do
    mvarId.checkNotAssigned `blasterAdmit
    let mvarType ← mvarId.getType >>= instantiateMVars
    let u ← getLevel mvarType
    mvarId.assign (mkApp (mkConst ``blasterProven [u]) mvarType)

/-- Warn that the proof uses `blasterProven`, unless `warn.sorry` is false, as for `sorry`:
    with `gap` when `optimizerClosed`, since then the optimizer proved the goal by rewriting and
    the replay should have reconstructed it, else with the text of an SMT-verified goal. -/
private def warnBlasterProven (optimizerClosed : Bool) (gap : MessageData) : MetaM Unit := do
  unless (← getOptions).getBool `warn.sorry true do return
  if optimizerClosed then logWarning gap
  else logWarning "declaration uses 'blasterProven' (SMT-verified, no proof term)"

/-- Introduce the binders of `goalType` and apply the proof stack, with `records` as in
    `applyProofStack`. In the steps, the first optimizer binders `optBinders`, as many as the
    introduced binders, are replaced by these in order (see `pairBinders`), and in the steps
    `othersIn` accepts, each of `others`, an optimizer binder paired with an index, by the
    introduced binder at that index.
    Returns the proof of `goalType`, the goal the replay left in it and how it left each binder. -/
private def replayProofStack (goalType : Expr) (proofStack : Array Blaster.Optimize.ProofStep)
    (optBinders : Array (Option FVarId)) (records := false) (others : Array (FVarId × Nat) := #[])
    (othersIn : Blaster.Optimize.ProofStep → Bool := fun _ => true) :
    MetaM (Expr × MVarId × Array ReplayedBinder) := do
  let proofMVar ← mkFreshExprMVar goalType
  let numBinders ← forallTelescope goalType fun fvars _ => pure fvars.size
  let (goalFVarIds, g) ← proofMVar.mvarId!.introNP numBinders
  let (opt, goal) := pairBinders optBinders goalFVarIds
  let proofStack := substProofStackFVars proofStack opt goal
  let proofStack := substProofStackFVars proofStack (others.map (·.1))
    (others.map (goalFVarIds[·.2]!)) othersIn
  let (g, binders) ← applyProofStack g proofStack goalFVarIds records
  return (proofMVar, g, binders)

/-- Close with refl the goal `g` that the replay of `numSteps` steps left in `proofMVar`, a proof
    of `goalType`.
    On failure, admit via `blasterProven` with one `warnBlasterProven`, or throw when `admit` is
    false. -/
private def closeReplay (goalType proofMVar : Expr) (g : MVarId) (numSteps : Nat)
    (optimizerClosed admit : Bool) : MetaM Expr := do
  let closed ← closeTrivially g
  unless closed do
    unless admit do throwError m!"blaster: reconstruction gap\n{.ofGoal g}"
    warnBlasterProven optimizerClosed
      m!"blaster: reconstruction gap ({numSteps} steps), admitted via `blasterProven`\n{.ofGoal g}"
    blasterAdmit g
  -- a step may carry an optimizer fvar the replay did not map, which the kernel would reject
  let pf ← instantiateMVars proofMVar
  let lctx ← getLCtx
  unless pf.hasFVar && (collectFVars {} pf).fvarIds.any (!lctx.contains ·) do
    return proofMVar
  unless admit do throwError "blaster: reconstruction gap (unmapped free variable)"
  -- a goal the replay left has already warned
  if closed then
    warnBlasterProven optimizerClosed
      m!"blaster: reconstruction gap (unmapped free variable), admitted via `blasterProven`"
  let m ← mkFreshExprMVar goalType
  blasterAdmit m.mvarId!
  return m

/-- Prove a goal by `replayProofStack`, then `closeReplay`. -/
private def proveByProofStack (goalType : Expr) (proofStack : Array Blaster.Optimize.ProofStep)
    (optBinders : Array (Option FVarId)) (optimizerClosed : Bool) (admit := true) :
    MetaM (Expr × Array ReplayedBinder) := do
  let (proofMVar, g, binders) ← replayProofStack goalType proofStack optBinders
  return (← closeReplay goalType proofMVar g proofStack.size optimizerClosed admit, binders)

/-- The instance arguments of the proofs of `steps`, in the optimizer context.
    They carry the instances the optimizer built, e.g. the `Nonempty` of an eliminated binder. -/
private def stepInstances (steps : Array Blaster.Optimize.ProofStep) : MetaM (Array Expr) := do
  let mut insts := #[]
  for s in steps do
    let p ← match s with
      | .rewrite p _ _ | .exact p => pure p
      | .unfold _ | .resolve .. | .eta .. | .recFun .. => continue
    let .const c _ := p.getAppFn | continue
    let mut ty := (← getConstInfo c).type
    for a in p.getAppArgs do
      let .forallE _ _ b bi := ty | break
      if bi.isInstImplicit then insts := insts.push a
      ty := b
  return insts

/-- The instances `insts` of the steps (see `stepInstances`) given the first lhs arguments
    `args`, which the optimizer binders `optBinders` stand for (see `pairBinders`), those the
    context holds. -/
private def instancesAt (insts : Array Expr) (optBinders : Array (Option FVarId))
    (args : Array Expr) : MetaM (Array Expr) := do
  let (opt, args) := pairBinders optBinders args
  let lctx ← getLCtx
  return (insts.map (·.replaceFVars (opt.map mkFVar) args)).filter fun a =>
    !a.hasAnyFVar (!lctx.contains ·)

/-- An inhabitant of the non-Prop type `t` by `mkInhabitantFor`, with `insts` as local instances
    and the values of `params` as candidates, reduced so that `Sort u` gives `PUnit` and the next
    binders of that type find an instance. -/
private def inhabitant (t : Expr) (insts params : Array Expr) : MetaM Expr := do
  let rec go (i : Nat) (fvars : Array Expr) : MetaM Expr := do
    if h : i < insts.size then
      withLetDecl `inst (← inferType insts[i]) insts[i] fun x => go (i + 1) (fvars.push x)
    else
      -- the inhabitant is abstracted over `params`
      let v ← mkInhabitantFor m!"blaster: an eliminated binder" params t
      whnf ((v.beta params).replaceFVars fvars insts)
  go 0 #[]

/-- `true` iff `proveForallEq` can transport the binders `xs` of `lhs` to the binders `ys` of
    `rhs` they are matched with by `idx`, `Q` being the body of `rhs`: each matched pair has the
    same type, or is a hypothesis on which `rhs` does not depend. Whether the replay rewrites
    the two types alike is only known after it, in `proveForallEq`. -/
private def forallEqTransports (xs ys : Array Expr) (Q : Expr) (idx : Array (Option Nat)) :
    MetaM Bool := do
  let (f, t) := matchedPairs xs ys idx
  for j in [:ys.size] do
    let some i := idx[j]! | continue
    let x := xs[i]!
    let ty := (← inferType ys[j]!).replaceFVars f t
    unless ← isDefEq (← inferType x) ty do
      unless ← isProof x do return false
      let y := ys[j]!.fvarId!
      if Q.containsFVar y || (← (ys.extract (j + 1) ys.size).anyM fun y' => do
          return (← inferType y').containsFVar y) then
        return false
  return true

/-- Prove `(∀ xs, P) = (∀ ys, Q)`, with the first `p` binders of `lhs` and `q` of `rhs` opened
    and matched by `matchBinders`, from a single replay of `∀ xs, P = Q`, when
    `forallEqTransports` holds. The opened binders of `lhs` without a match are those that
    `proveGoalByProofStack` finds the COI rule eliminates, so the equation holds whatever their
    value, and the hypotheses before one that only opening eliminates.
    The replay rewrites the hypotheses, so its record of each binder gives
    - for a kept hypothesis whose type changes, the equation that casts it,
    - for the type of its match when it differs, replayed as a hypothesis just before it, the
      equation that casts it to the same form,
    - for an eliminated hypothesis, the type it was rewritten to, closed when trivial, else the
      goal is left as a gap.
    An eliminated binder that is not a proof, on either side, gets an `inhabitant`, with the
    instances `insts` the steps carry (see `stepInstances`). Without one, the goal is left as a
    gap. -/
private def proveForallEq (lhs rhs : Expr) (p q : Nat) (idx : Array (Option Nat))
    (steps : Array Blaster.Optimize.ProofStep) (optBinders rhsBinders : Array (Option FVarId))
    (insts : Array Expr) : MetaM Expr := do
  let lctx ← getLCtx
  let localInsts ← getLocalInstances
  forallBoundedTelescope lhs (some p) fun xs P => forallBoundedTelescope rhs (some q) fun ys Q => do
    let (f, t) := matchedPairs xs ys idx
    let toX (e : Expr) := e.replaceFVars f t
    let rhsOf (i : Nat) := idx.findIdx? (· == some i)
    -- the type of the `y` matched with each `x` whose type differs, replayed as a hypothesis `w`
    -- just before `x`, to compare both in the form the steps leave them in
    let wTypes ← (List.range xs.size).toArray.mapM fun i => do
      let some j := rhsOf i | return none
      let ty := toX (← inferType ys[j]!)
      if ty.hasAnyFVar (fun v => ys.contains (mkFVar v)) then return none
      return if ← isDefEq (← inferType xs[i]!) ty then none else some ty
    withLocalDeclsDND ((wTypes.filterMap id).map (`w, ·)) fun wFVars => do
    -- the replayed binders, the position of each `x` among them, and their optimizer binders
    let mut ws : Array (Option Expr) := #[]
    let mut vars := #[]
    let mut pos := #[]
    let mut opts := #[]
    for i in [:xs.size] do
      let w? := if wTypes[i]!.isSome then wFVars[(wTypes.extract 0 i).countP (·.isSome)]? else none
      ws := ws.push w?
      if let some w := w? then
        vars := vars.push w
        opts := opts.push none
      pos := pos.push vars.size
      vars := vars.push xs[i]!
      opts := opts.push optBinders[i]?.join
    let innerType ← mkForallFVars vars (← mkEq P (toX Q))
    -- `rhsBinders`, given only when the goal is the optimizer's input, records the head binders
    -- of `rhs` in order, up to a cached forall or a `False` binder: the fvar of each opened `y`,
    -- `none` for one dropped before it was opened. `others` maps each opened `y` that `idx`
    -- matches to its binder of `lhs`, in the steps `onQ` accepts: the rewrites recorded below the
    -- last opened `y`, and the steps of the other kinds. Mapped, the other steps on `rhs`,
    -- outside the replayed equation, would rewrite the binders of `lhs` too.
    let others := (List.range ys.size).toArray.filterMap fun j => do
      return (← rhsBinders[j]?.join, pos[← idx[j]!]!)
    let last := ((rhsBinders.extract 0 ys.size).filterMap id).back?
    let onQ : Blaster.Optimize.ProofStep → Bool
      | .rewrite _ _ bs => bs.any (some ·.fvar == last)
      | _ => true
    -- out of the telescopes, or the replay could close it with one of their fvars
    let (inner, g, bs) ← withLCtx lctx localInsts do
      replayProofStack innerType steps opts (records := true) others onQ
    let inner ← withLCtx lctx localInsts do
      closeReplay innerType inner g steps.size false (admit := false)
    -- an ill-typed value built from the replay's records is a gap, not a kernel error
    let checkValues (vs : Array Expr) : MetaM Unit := do
      for v in vs do
        unless ← wellTypedStep v do throwError "blaster: an ill-typed binder value{indentExpr v}"
    -- the equations are only needed here, so their lemma arguments are instantiated here
    let bs ← bs.mapM fun b => return { b with eq? := ← b.eq?.mapM (·.mapM instantiateMVars) }
    let instsAt := instancesAt insts optBinders
    -- given the lhs arguments, the rhs binders and the steps' instances in the current context
    let fwd ← withLocalDeclD `h lhs fun h => do
      let mut xargs := #[]
      -- the arguments of `inner`, with the `y` of each `w`
      let mut args := #[]
      -- the replay fvars of the binders already given, and their values
      let mut fs := #[]
      let mut vs := #[]
      for i in [:xs.size] do
        let b := bs[pos[i]!]!
        let replaceFVars (e : Expr) := replaceFVarsBeta e fs vs
        if ws[i]!.isSome then
          if let some j := rhsOf i then args := args.push ys[j]!
        let t := replaceFVars b.type
        let ft := replaceFVars b.finalType
        let e? := b.eq?.map (·.map replaceFVars)
        -- the value of the binder and of its rewritten form
        let (x, z) ← match rhsOf i with
          | some j => do
            let y := ys[j]!
            let ty ← inferType y
            if ← isDefEq ty t then
              pure (y, ← e?.elim (pure y) (·.toFinal y))
            else if ws[i]!.isSome then
              -- through the form the replay leaves `w` in
              let bw := bs[pos[i]! - 1]!
              let fw := replaceFVars bw.finalType
              let zw ← (bw.eq?.map (·.map replaceFVars)).elim (pure y) (·.toFinal y)
              unless ← isDefEq fw ft do
                throwError m!"blaster: the replay leaves the binder {xs[i]!} with type\
                  {indentExpr ft}\nand its match with type{indentExpr fw}"
              pure (← e?.elim (pure zw) (·.ofFinal zw), zw)
            else
              unless e?.isSome && (← isDefEq ty ft) do
                throwError m!"blaster: the replay leaves the binder {xs[i]!} with type{indentExpr ft}
not{indentExpr ty}"
              pure (← e?.get!.ofFinal y, y)
          | none =>
            if ← isProp ft then
              let m ← mkFreshExprMVar ft
              unless ← closeTrivially m.mvarId! do
                throwError "blaster: the eliminated hypothesis {xs[i]!} is rewritten to {ft}"
              let z ← instantiateMVars m
              pure (← e?.elim (pure z) (·.ofFinal z), z)
            else
              let v ← inhabitant t (← instsAt xargs) ys
              pure (v, ← e?.elim (pure v) (·.toFinal v))
        xargs := xargs.push x
        args := args.push x
        fs := fs.push (mkFVar b.fvar)
        vs := vs.push x
        if b.final != b.fvar then
          fs := fs.push (mkFVar b.final)
          vs := vs.push z
      checkValues args
      mkLambdaFVars (#[h] ++ ys) (← mkAppM ``cast #[mkAppN inner args, mkAppN h xargs])
    let bwd ← withLocalDeclD `h rhs fun h => do
      let mut zs := #[]
      -- the arguments of `inner`, and the value of each `w` from the value of its `x`
      let mut args := #[]
      let mut wvs := #[]
      let mut fs := #[]
      let mut vs := #[]
      for i in [:xs.size] do
        let b := bs[pos[i]!]!
        let z ← b.eq?.elim (pure xs[i]!) fun e => (e.map (replaceFVarsBeta · fs vs)).toFinal xs[i]!
        let wv ← ws[i]!.mapM fun _ => do
          let bw := bs[pos[i]! - 1]!
          bw.eq?.elim (pure z) fun e => (e.map (replaceFVarsBeta · fs vs)).ofFinal z
        args := args ++ wv.toArray.push xs[i]!
        wvs := wvs.push wv
        zs := zs.push z
        fs := fs.push (mkFVar b.fvar)
        vs := vs.push xs[i]!
        if b.final != b.fvar then
          fs := fs.push (mkFVar b.final)
          vs := vs.push z
      let insts ← instsAt xs
      let mut yargs := #[]
      for j in [:ys.size] do
        let ty := (← inferType ys[j]!).replaceFVars (ys.extract 0 j) yargs
        let some i := idx[j]! | yargs := yargs.push (← inhabitant ty insts xs)
        let a ← if ← isDefEq ty (← inferType xs[i]!) then pure xs[i]!
          else if let some wv := wvs[i]! then pure wv
          else if ← isDefEq ty (← inferType zs[i]!) then pure zs[i]!
          else throwError "blaster: the type of the binder {xs[i]!} changes"
        yargs := yargs.push a
      checkValues (args ++ yargs)
      mkLambdaFVars (#[h] ++ xs) (← mkAppM ``cast #[← mkEqSymm (mkAppN inner args), mkAppN h yargs])
    let pf ← mkAppM ``propext #[← mkAppM ``Iff.intro #[fwd, bwd]]
    -- the records of the replay are in its own context, none of whose fvars may be left
    if pf.hasAnyFVar (!lctx.contains ·) then throwError "blaster: a replay fvar is left in the proof"
    return pf

/-- Return `Optimize.command sOpts e`, run without a heartbeat limit.
    NOTE: `command` rewinds the name generator. The replay must not reuse the optimizer's names. -/
def optimizeForReplay (sOpts : BlasterOptions) (e : Expr) : MetaM (Expr × TranslateEnv) := do
  let r ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
    Blaster.Optimize.command sOpts e
  setNGen { namePrefix := ← mkFreshId }
  return r

/-- Given the step `.recFun lhs rhs bs`, return in the context extended with the binders `bs`:
     - When `lhs` and `rhs` are defeq with reducible and instance transparency, a proof of
       `lhs = rhs` by `rfl`;
     - Otherwise, `∀ xs, lhs = rhs` over the fvars `xs` it depends on, and `xs`.
    Return `none` when this statement is not closed, e.g., an fvar is neither in the context nor
    in `bs`. -/
private def recFunStatement (lhs rhs : Expr) (bs : List Blaster.Optimize.OpenBinder) :
    MetaM (Option (Expr ⊕ (Expr × Array Expr))) := do
  let lctx := bs.foldr (init := ← getLCtx) fun b l =>
    if l.contains b.fvar then l else l.mkLocalDecl b.fvar `x b.type
  withLCtx lctx (← getLocalInstances) do
    try
      let eq ← mkEq lhs rhs
      if ← withReducibleAndInstances (isDefEq lhs rhs) then
        return some (.inl (← mkExpectedTypeHint (← mkEqRefl lhs) eq))
      -- the fvars of `eq` and of their types, from the innermost one
      let mut need : Std.HashSet FVarId := (collectFVars {} eq).fvarIds.foldl (·.insert ·) {}
      for d in lctx.decls.toArray.reverse do
        let some d := d | continue
        if need.contains d.fvarId then
          need := (collectFVars {} d.type).fvarIds.foldl (·.insert ·) need
      unless need.toArray.all lctx.contains do return none
      let xs := lctx.foldl (init := #[]) fun xs d =>
        if need.contains d.fvarId then xs.push d.toExpr else xs
      let stmt ← mkForallFVars xs eq
      return if stmt.hasFVar || stmt.hasMVar then none else some (.inr (stmt, xs))
    catch _ => return none

/-- Return `true` iff the theorem `n` depends on a gap, i.e., on `sorryAx` or `blasterProven`. -/
private def dependsOnGap (n : Name) : MetaM Bool := do
  let axs ← collectAxioms n
  return axs.contains ``sorryAx || axs.contains ``blasterProven

/-- Return the theorem of the closed `stmt` in the cache of `mkAuxTheorem`, unless it depends on a
    gap. -/
private def cachedTheorem? (stmt : Expr) : MetaM (Option Expr) := do
  -- the key of the cache: `stmt` over the universe parameters `mkAuxTheorem` gives it
  let c ← Closure.mkValueTypeClosure stmt (mkConst ``True) false
  let env ← getEnv
  let key := { type := c.type, isPrivate := !env.isExporting }
  let some (n, us) := (auxLemmasExt.getState env).lemmas.find? key | return none
  unless us == c.levelParams.toList do return none
  if ← dependsOnGap n then return none
  return some (mkConst n c.levelArgs.toList)

/-- Return a theorem of the closed `stmt`, cached or proved by `proveRecFunEq`, or `none` when
    there is none or it depends on a gap. -/
private def recFunTheorem (stmt : Expr) (busy : NameSet) (close : NameSet → MVarId → MetaM Bool) :
    MetaM (Option Expr) := do
  let s ← saveState
  try
    if let some thm ← cachedTheorem? stmt then return some thm
    let some pf ← withLCtx {} {} (proveRecFunEq stmt busy close) | s.restore; return none
    -- NOTE: a rejected theorem of `stmt` in the cache is replaced, not returned
    let thm ← mkAuxTheorem stmt pf (cache := false)
    if ← dependsOnGap thm.getAppFn.constName! then s.restore; return none
    return some thm
  catch _ => s.restore; return none

/-- Return `steps` with each `.recFun lhs rhs bs` replaced by a rewrite step proving `lhs = rhs`,
    or dropped without proof. -/
private def proveRecFunSteps (steps : Array Blaster.Optimize.ProofStep) (busy : NameSet)
    (close : NameSet → MVarId → MetaM Bool) : MetaM (Array Blaster.Optimize.ProofStep) := do
  unless steps.any (· matches .recFun ..) do return steps
  let mut failed : Std.HashSet Expr := {}
  let mut out := #[]
  for s in steps do
    match s with
    | .recFun lhs rhs bs =>
      match ← recFunStatement lhs rhs bs with
      | none => pure ()
      | some (.inl pf) => out := out.push (.rewrite pf false bs)
      | some (.inr (stmt, xs)) =>
        if failed.contains stmt then continue
        match ← recFunTheorem stmt busy close with
        | some thm => out := out.push (.rewrite (mkAppN thm xs) false bs)
        | none => failed := failed.insert stmt
    | s => out := out.push s
  return out

/-- Prove `goalType`, a goal the optimizer found valid, from its proof stack, with the goal
    binders the optimizer recorded, `optBinders` and `rhsBinders` (see `goalSpineSide?`).
    `eliminated` holds the opened binders eliminated by the COI rule.
    `rhsBinders` stand for binders of `rhs` only when `goalType` is the optimizer's input and is
    itself the equation (for `∀ a, A = B` the replay on the whole goal ignores them), so a caller
    that proves another goal, as the gate does with `input = expected`, passes none.
    An equation of foralls whose binders `matchBinders` matches and `forallEqTransports`
    accepts is proved by `proveForallEq`, with the binders of `lhs` opened up to the first one
    without a match that the COI rule may not eliminate, or up to the last one that only opening
    eliminates, when later. Any other goal, or one where no binder is opened, is proved by the
    replay on the whole goal, whose `refl` closes sides equal up to binder names. A gap reports
    the goal of the path taken.
    The choice rests on `eliminated` and on two premises: no rule of the optimizer but COI drops a
    binder that is not a proof, and a binder without a match stands for a binder of `rhs` only
    when the body of `rhs` unfolds to a forall over one that is not a proof. A goal out of these
    premises takes a route that leaves it as a gap.
    A replay that fails, or whose proof depends on `sorryAx`, is a gap, admitted via
    `blasterProven`, or an error when `admit` is false, as in the `#testOptimize` gate.
    The `.recFun` steps are proved first. A goal left by their induction is proved by the
    optimizer and this function, with `admit` false and `busy` holding the functions under
    induction. -/
partial def proveGoalByProofStack (goalType : Expr) (proofStack : Array Blaster.Optimize.ProofStep)
    (optBinders rhsBinders : Array (Option FVarId)) (eliminated : Array FVarId)
    (optimizerClosed : Bool) (admit := true) (busy : NameSet := {}) : MetaM Expr := do
  let close (busy : NameSet) (g : MVarId) : MetaM Bool := withLCtx {} {} do
    let xs := (← g.getDecl).lctx.foldl (init := #[]) fun xs d =>
      if d.isImplementationDetail then xs else xs.push d.fvarId
    let (_, g) ← g.revert xs (preserveOrder := true)
    let ty ← instantiateMVars (← g.getType)
    -- the optimizer resets the heartbeat count of the replay
    let hb ← IO.getNumHeartbeats
    let (optExpr, env) ← try optimizeForReplay default ty finally IO.setNumHeartbeats hb
    unless optExpr.isConstOf ``True do return false
    let p := env.proofEnv
    g.assign (← proveGoalByProofStack ty p.proofStack p.optBinders.goal p.optBinders.rhs
      p.optBinders.eliminated true (admit := false) busy)
    return true
  -- the optimizer sees the goal without its `let`s, so its binders are found below them
  let goalType ← if (hasLet goalType {}).1 then zetaLets goalType else pure goalType
  -- the numbers of `lhs` and `rhs` binders to open, when the goal is an equation of foralls they
  -- match
  let forallEq? (proofStack : Array Blaster.Optimize.ProofStep) :
      MetaM (Option (Expr × Expr × Nat × Nat × Array (Option Nat) × Array Expr)) := do
    let some (_, lhs, rhs) := goalType.eq? | return none
    unless ← isProp lhs do return none
    let numBinders ← forallTelescope lhs fun fvars _ => pure fvars.size
    if numBinders == 0 || rhs.isConstOf ``True then return none
    -- only the binders `rhs` shows, as opening more unfolds its body (e.g. `¬ a`), so a
    -- hypothesis a rule folds into that body is left unmatched, and stays in the bodies
    let k := min numBinders rhs.getNumHeadForalls
    -- the other equations go to the replay on the whole goal, e.g. a binder type with a
    -- rewritten closed subterm
    let insts ← stepInstances proofStack
    -- binders recorded as eliminated by the COI rule
    let recorded (bs : Array (Option FVarId)) (n : Nat) : Array Bool :=
      (Array.range n).map fun i => bs[i]?.join.any eliminated.contains
    let some (p, q, idx) ← forallTelescope lhs fun xs _ =>
        forallBoundedTelescope rhs (some k) fun ys Q => do
          let xElim := recorded optBinders xs.size
          let some idx ← matchBinders ys xs xElim (recorded rhsBinders ys.size)
            | return none
          -- a binder without a match is opened only when eliminated by the COI rule, i.e., when
          -- recorded in `eliminated` or when it is not a proof (unless `Q` hides a binder it may
          -- stand for). Any other one stays in the bodies.
          let hidesData ← forallTelescopeReducing Q fun zs _ =>
            zs.anyM fun z => return !(← isProof z)
          let stays (i : Nat) : MetaM Bool := do
            return !idx.contains (some i) && !xElim[i]! && (hidesData || (← isProof xs[i]!))
          -- the replay applies the step of the COI rule with the `Nonempty` instance the step
          -- carries, else with one it synthesizes, so an eliminated binder of a type with
          -- neither is eliminated only opened, with an `inhabitant`
          let stepInsts ← instancesAt insts optBinders xs
          let opened ← (List.range xs.size).filterM fun i => do
            if idx.contains (some i) || (← stays i) then return false
            let ne ← mkAppM ``Nonempty #[← inferType xs[i]!]
            if ← stepInsts.anyM fun a => do isDefEq (← inferType a) ne then return false
            return (← synthInstance? ne).isNone
          -- the binders before the first that stays are opened, and those up to the last that is
          -- eliminated only opened, a hypothesis that stays included, as a replay of a body with
          -- that binder in it cannot eliminate it. The binders left stay in the bodies, with the
          -- `ys` matched with them.
          -- a binder dropped before being opened (`none` in `optBinders` or `rhsBinders`) stays
          -- in the bodies, with the binders after it and their matches
          -- NOTE: the `ys` before `q` only match `xs` before `p`
          let dropped (bs : Array (Option FVarId)) (n : Nat) :=
            ((bs.extract 0 n).findIdx? (·.isNone)).getD n
          let qDropped := dropped rhsBinders ys.size
          let p := min (dropped optBinders xs.size) <| max
            ((← (List.range xs.size).findM? stays).getD xs.size)
            ((opened.getLast?.map (· + 1)).getD 0)
          let p := (idx.extract qDropped ys.size).foldl (fun p i => min p (i.getD p)) p
          let q := min qDropped <|
            (idx.findIdx? fun | some i => i ≥ p | none => false).getD ys.size
          let Q ← mkForallFVars (ys.extract q ys.size) Q
          let (xs, ys, idx) := (xs.extract 0 p, ys.extract 0 q, idx.extract 0 q)
          return if p > 0 && (← forallEqTransports xs ys Q idx) then some (p, q, idx) else none
      | return none
    return some (lhs, rhs, p, q, idx, insts)
  let prove (proofStack : Array Blaster.Optimize.ProofStep) : MetaM Expr := do
    match goalType.eq? with
    | some (_, lhs, rhs) =>
      -- `P = True`: prove P directly, then lift via eq_true
      if rhs.isConstOf ``True && (← isProp lhs) then
        let (pf, _) ← proveByProofStack lhs proofStack optBinders optimizerClosed admit
        return ← mkAppM ``eq_true #[pf]
    | none => pure ()
    if let some (lhs, rhs, p, q, idx, insts) ← forallEq? proofStack then
      return ← proveForallEq lhs rhs p q idx proofStack optBinders rhsBinders insts
    return (← proveByProofStack goalType proofStack optBinders optimizerClosed admit).1
  -- the proof may depend on `sorryAx`, through a term of the optimizer it embeds or a definition
  -- the optimizer unfolds whose body has a `sorry`: it is then a gap, whatever the path
  let proveSorryFree : MetaM Expr := do
    let pf ← instantiateMVars (← prove (← proveRecFunSteps proofStack busy close))
    if containsSorry pf then throwError "the proof depends on `sorryAx`"
    return pf
  let s ← saveState
  -- also a replay out of heartbeats, whose admission then needs a fresh count. The restored
  -- state drops the warning of a gap the replay admitted, so the admission warns once
  tryCatchRuntimeEx proveSorryFree fun e => do
    s.restore
    unless admit do throw e
    warnBlasterProven optimizerClosed
      m!"blaster: reconstruction gap, admitted via `blasterProven`\n{e.toMessageData}"
    withCurrHeartbeats do
      let m ← mkFreshExprMVar goalType
      blasterAdmit m.mvarId!
      return m

@[tactic blasterTactic]
def blasterTacticImp : Tactic := fun stx =>
  withMainContext $ do
   -- Parse options in any order
   let opts := stx[1].getArgs
   let sOpts ← parseSolveOptions opts default
   let goal ← revertHypotheses (← getMainGoal)
   let env := {(default : TranslateEnv) with optEnv.options.solverOptions := sOpts}
   let ((result, optExpr), finalEnv) ←
     withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) $ do
       IO.setNumHeartbeats 0
       Translate.main (← goal.getType) (logUndetermined := false) |>.run env
   -- the head binders added by `Translate.main` for the local `Prop` axioms are removed
   -- from the binder records and from the steps
   -- NOTE: a step using one of them keeps an unmapped fvar (reconstruction gap)
   let numAxioms :=
     finalEnv.proofEnv.input.getNumHeadForalls - (← goal.getType).getNumHeadForalls
   let optBinders := finalEnv.proofEnv.optBinders.goal
   let axiomBinders := (optBinders.extract 0 numAxioms).filterMap id
   let proofStack := substProofStackFVars finalEnv.proofEnv.proofStack axiomBinders axiomBinders
   let optBinders := optBinders.extract numAxioms optBinders.size
   let rhsBinders := finalEnv.proofEnv.optBinders.rhs
   let eliminated := finalEnv.proofEnv.optBinders.eliminated
   match result with
   | .Valid =>
        -- `optExpr == True` ⟹ proved by rewriting (no SMT)
        let optimizerClosed := optExpr.isConstOf ``True
        goal.assign (← proveGoalByProofStack (← goal.getType) proofStack optBinders rhsBinders
          eliminated optimizerClosed)
   | .Falsified cex => throwTacticEx `blaster goal "Goal was falsified (see counterexample above)"
   | .Undetermined =>
        let newGoal ← goal.replaceTargetDefEq optExpr
        replaceMainGoal [newGoal]

  where

    @[always_inline, inline]
    revertHypotheses (goal : MVarId) : TacticM MVarId :=
      goal.withContext $ do
        -- Get all hypotheses from the local context
        let lctx ← getLCtx
        let mut hyps := #[]
        for decl in lctx do
          if decl.isImplementationDetail then continue
          if ← isProp decl.type then
            hyps := hyps.push decl.fvarId
        -- revert hyp from context
        hyps.foldrM
          (fun h g => do
             let (_, g) ← g.revert #[h]
             return g) goal

end Blaster.Tactic
