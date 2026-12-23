/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Attr
public import AbcDConjecture.Transcendence.Eff.Core
public import AbcDConjecture.Transcendence.Eff.Data
public import AbcDConjecture.Transcendence.Eff.Program
public meta import AbcDConjecture.Transcendence.Eff.Rules
public meta import AbcDConjecture.Transcendence.Eff.Steps
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.PrettyPrinter.Delaborator.Basic

/-!
# Uniform computability by partial recursive realizability

`Eff f` expresses effective evaluation of `f`, including dependent and higher-order functions. For
a proposition it expresses decision, and for a task it expresses solvability.
`Can (ALL ..., A ⟶ₑ INPUT ..., B)` asks for one procedure, uniform in the hidden parameters, that
solves `B` given a solution of `A` and the encoded input.

An effective procedure for addition and effective function evaluation give a procedure computing
`fun x f => f (f x) + f (x + x)`. By contrast, a hidden parameter may appear in the specification
but not in the procedure. For example, a procedure on represented lists can be required to be
uniform in the element type and its representation.

## Examples

Given a decision procedure for `p`, one can produce `n : ℕ` with `n = 0 ↔ p`. From a procedure
finding `y` with `Good x y` given `x`, applying it twice gives `z` with `∃ y, Good x y ∧ Good y z`.
The first projection is effective uniformly in the represented type, so if `f : ℕ → ℕ` is given
effectively, the map `p ↦ f (p.1)` is effective as well.
-/

public meta section

namespace AbcDConjecture.Transcendence.Effective.Tactic
namespace Search

open Lean Meta

structure Config extends MatchConfig where
  hoist : Bool := true
  skip : Array Name := #[]
  maxSteps : Nat := 1000
  maxDepth : Nat := 100
  unfoldValues : Array Name := #[]

structure Query where
  task : Expr
  intros : Bool
  deriving BEq, Hashable

structure Frame where
  env : Expr
  id : Nat
  localRules : RuleTree
  lctx : LocalContext
  instances : LocalInstances
  through : Bool

structure Context where
  config : Config
  globalRules : RuleTree
  frame : Frame
  parents : List Frame := []
  slot : MVarId
  path : List Query := []

def Context.env (ctx : Context) : Expr := ctx.frame.env

def Context.localRules (ctx : Context) := ctx.frame.localRules

def newFrame (env : Expr) (id : Nat) (localRules : RuleTree) (through : Bool) :
    MetaM Frame :=
  return ⟨env, id, localRules, ← getLCtx, ← getLocalInstances, through⟩

structure State where
  memo : Std.HashMap (Nat × Expr) Evidence := {}
  failures : PersistentHashMap (Nat × Query) (List MessageData) := {}
  error : List MessageData := []
  nextFrame : Nat := 1
  steps : Nat := 0

abbrev SearchM := ReaderT Context (StateRefT State MetaM)
abbrev Result := Option Evidence
abbrev Solve := Expr → SearchM Result

abbrev Hook := Solve → Expr → SearchM Result

def noHook : Hook := fun _ _ => return none

def here : SearchM Expr :=
  return (← read).env

def uniform? (ev : Evidence) : SearchM Result := do
  ev.uniform? (← read).slot

def recordFailure (path : List MessageData) : SearchM Unit :=
  modify fun st => if st.error.isEmpty then { st with error := path } else st

def stuck (msg : MessageData) : SearchM Result := do
  trace[Eff] "{msg}"
  recordFailure [← addMessageContext msg]
  return none

partial def usable (ty : Expr) : Bool :=
  let ty := ty.consumeMData
  if ty.isForall then usable ty.bindingBody! else (claim? ty).isSome

def addHyp (rules : RuleTree) (hyp : Expr) : MetaM RuleTree := do
  let ty ← instantiateMVars (← inferType hyp)
  if usable ty then return addRules rules (← compileRules {} ty hyp)
  else return rules

def collectLocal : MetaM RuleTree := do
  let mut rules := {}
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      rules ← addHyp rules decl.toExpr
  return rules

def inFrame {α : Type} (env : Expr) (hyps : Array Expr)
    (k : SearchM α) (through : Bool := false) : SearchM α := do
  let id := (← get).nextFrame
  modify fun st => { st with nextFrame := id + 1 }
  let mut rules := (← read).localRules
  for hyp in hyps do rules ← addHyp rules hyp
  let frame ← newFrame env id rules through
  withReader (fun ctx => { ctx with frame, parents := ctx.frame :: ctx.parents }) k

private def fromMemo? (A : Expr) : SearchM Result := do
  let ctx ← read
  for frame in ctx.frame :: ctx.parents do
    if let some ev := (← get).memo[(frame.id, A)]? then
      return ev.weakenTo? frame.env ctx.env A
  return none

private def searching (q : Query) (go : SearchM Result) : SearchM Result := do
  if let some ev ← fromMemo? q.task then return some ev
  let ctx ← read
  if ctx.path.contains q then return ← stuck m!"cycle on {q.task}"
  if ctx.path.length >= ctx.config.maxDepth then
    return ← stuck m!"search depth exceeded on {q.task}"

  let key := (ctx.frame.id, q)
  let failures := (← get).failures
  if let some err := failures.find? key then
    recordFailure err
    return none
  if (← get).steps >= ctx.config.maxSteps then
    throwError "eff: exceeded {ctx.config.maxSteps} steps at{indentExpr q.task}"
  let parentErr := (← get).error
  modify fun st => { st with steps := st.steps + 1, error := [] }
  let r ← withReader (fun ctx => { ctx with path := q :: ctx.path }) go
  match r with
  | some ev =>
    modify fun st => { st with
      memo := st.memo.insert (ctx.frame.id, q.task) ev, failures, error := parentErr }
  | none =>
    let elt ← addMessageContext (.ofExpr q.task)
    modify fun st =>
      let err := elt :: st.error
      { st with failures := st.failures.insert key err,
                error := if parentErr.isEmpty then err else parentErr }
  return r

def viaPlan (solve : Solve) (p : Plan) : SearchM Result := do
  let env ← here
  let some src := p.source? env | return none
  let some src ← uniform? src | return ← stuck "non-uniform rule use"
  let mut args := #[]
  for task in p.subgoals do
    let some ev ← solve task | return none
    args := args.push ev
  return some (p.build env src args)

def viaRule (solve : Solve) (rule : Rule) (target : Expr) : SearchM Result := do
  if let .attributeRule name _ := rule.origin then
    if (← read).config.skip.contains name then return none
  let cfg := (← read).config.toMatchConfig
  let some p ← rule.plan? cfg target | return none
  trace[Eff] "match: {rule.label}"
  viaPlan solve p

def lookup (A : Expr) : SearchM (Array Rule) := do
  let ctx ← read
  let path ← Index.encode { locals := ← getLCtx, pattern := false } A
  let l := (Index.lookup ctx.localRules path).mergeSort Rule.before
  let g := (Index.lookup ctx.globalRules path).mergeSort Rule.before
  return l ++ g

def viaRules (solve : Solve) (A : Expr) : SearchM Result := do
  for rule in ← lookup A do
    if let some ev ← viaRule solve rule A then return some ev
  return none

def viaIntro (solve : Solve) (intros : Bool) (shape : Form) : SearchM Result := do
  let env ← here
  match shape with
  | .idle => return some .idle
  | .all scope true =>
    unless intros do return none
    let through ← if (← read).config.hoist then
        do pure (!(← isProp scope.α) && (← isClass? scope.α).isNone)
      else pure false
    withLocalDecl scope.name scope.bi scope.α fun x => do
      let .arrow A B ← form (scope.atArg x) | throwError "expected input arrow"
      withArrow env A `algorithm fun env' t h => inFrame env' #[x, h] (through := through) do
        let some ev ← solve B | return none
        return some (← (← ev.arrowIntro env A B t h).allIntro x)
  | .all scope false =>
    unless intros do return none
    withLocalDecl scope.name scope.bi scope.α fun x => inFrame env #[x] do
      let some ev ← solve (scope.atArg x) | return none
      return some (← ev.allIntro x)
  | .arrow A B =>
    withArrow env A `algorithm fun env' t h => inFrame env' #[h] do
      let some ev ← solve B | return none
      return some (← ev.arrowIntro env A B t h)
  | .both A B =>
    let some a ← solve A | return none
    let some b ← solve B | return none
    return some (.pair env A B a b)
  | .ensure p A =>
    let some h ← (← read).config.discharge p | return none
    let some ev ← solve A | return none
    return some (ev.ensure env p A h)
  | .some .. | .atom => return none

private def viaApp (solve solveFn : Solve) (target value : Expr) :
    SearchM Result := do
  let .app f x := value | return none
  let ty ← inferType f
  let u ← getLevel ty
  let .some inst ← trySynthInstance (mkApp (mkConst ``ERep [u]) ty) | return none

  let fnTask := mkGetE u ty inst f
  let .all scope true ← form fnTask | return none
  let .arrow A B ← form (scope.atArg x) | return none
  unless ← withTransparency (← read).config.transparency
      (do isDefEq (← normalize B) target) do
    return none
  let some ev ← solveFn fnTask | return none
  let some arg ← solve A | return none
  return some ((ev.spec x).apply (← here) A B arg)

private def viaNum (A : Expr) : SearchM Result := do
  unless A.isAppOfArity ``getE 3 do return none
  unless (← builtinRep? (A.getArg! 1)).any (·.isConstOf ``repNat) do return none
  uniform? (.num (← here) A.appArg!)

private def reduceValue (cfg : Config) (e : Expr) : MetaM Expr := withReducible do
  let v ← whnfCore e
  if v != e then return v
  let user := v.getAppFn.constName?.any (cfg.unfoldValues.contains ·)
  let v? ← if user then withDefault (unfoldDefinition? v) else unfoldDefinition? v
  if let some v := v? then whnfCore v
  else return e

private def hoisting (A : Expr) (k : SearchM Result) : SearchM Result := do
  let ctx ← read
  if !ctx.frame.through || A.hasExprMVar then return ← k
  let fvars := (collectFVars {} A).fvarIds
  let mut frame := ctx.frame
  let mut parents := ctx.parents
  for parent in ctx.parents do
    unless fvars.all parent.lctx.contains do break
    frame := parent
    parents := parents.tail
    unless parent.through do break
  if frame.id == ctx.frame.id then return ← k
  let some ev ← withReader (fun _ => { ctx with frame, parents }) <|
      withLCtx frame.lctx frame.instances k | return none
  return ev.weakenTo? frame.env ctx.env A

private def step (hook : Hook) (intros : Bool) (solve solveFn : Solve)
    (A : Expr) : SearchM Result := do
  let solveSame := if intros then solve else solveFn
  let shape ← form A
  if let .idle := shape then return some .idle
  if let some ev ← viaNum A then return some ev
  if let some ev ← viaRules solve A then return some ev
  if let some ev ← hook solve A then
    if let some ev ← uniform? ev then return some ev
    trace[Eff] "hook failed to produce uniform program"
  if A.isAppOfArity ``getE 3 then
    let v := A.appArg!
    if let some ev ← viaApp solve solveFn A v then return some ev
    if intros && (shape matches .all ..) then return ← viaIntro solve true shape
    let w ← reduceValue (← read).config v
    if w != v then solveSame (mkApp A.appFn! w)
    else return none
  else if let .atom := shape then
    if let some B ← expand? A then
      if let some ev ← solveSame B then return some ev
    viaApp solve solveFn A A
  else viaIntro solve intros shape

private partial def loop (hook : Hook) (intros : Bool) (target : Expr) : SearchM Result :=
  Meta.withIncRecDepth do
    let A ← normalize (← instantiateMVars target)
    hoisting A do
      withTraceNode `Eff (fun r => do
          match r with
          | .ok (some _) => return m!"success: {A}"
          | _ => return m!"failure: {A}") do
        searching ⟨A, intros⟩ (step hook intros (loop hook true) (loop hook false) A)

def solve (hook : Hook := noHook) : Solve := loop hook true

def newContext (config : Config) (globalRules : RuleTree) (hole : Hole) : MetaM Context := do
  return {
    config
    globalRules
    frame := ← newFrame hole.env 0 (← collectLocal) false
    slot := hole.slot
  }

def solveHole (hole : Hole) (config : Config) (globalRules : RuleTree)
    (hook : Hook := noHook) : MetaM Unit := hole.goal.withContext do
  let ctx ← newContext config globalRules hole
  let (result, st) ← (solve hook hole.task ctx).run {}
  let some ev := result
    | let path := st.error
      let cut := path.length - 8
      let suffix := (if cut > 0 then [m!"…"] else []) ++ path.drop cut
      throwError "eff failed after {st.steps} steps; one failure path (see trace.Eff, \
        trace.EffMatch for more):{indentD (MessageData.joinSep suffix "\n")}"
  hole.assign ev

end Search

open Lean Meta Elab Lean.Elab.Tactic

syntax effOption := "(" ident (" := " term)? ")"
syntax effLemma := ("-")? ident
syntax effOpts :=
  (ppSpace colGt effOption)* (ppSpace colGt &"only")? (ppSpace colGt "[" effLemma,* "]")?

def addNamedLemma (tree : RuleTree) (name : Name) : MetaM RuleTree :=
  withLCtx {} #[] do
    let sig := (← getAsyncConstInfo name).sig.get
    let info : RuleInfo := {
      origin := .attributeRule name false
      priority := eval_prio high
      levels := sig.levelParams
    }
    return addRules tree (← compileRules info sig.type
      (mkConst name (sig.levelParams.map Level.param)))

def parseEffOpts (opts : TSyntax ``effOpts) (init : Search.Config := {}) :
    TacticM (Search.Config × RuleTree) := do
  let stx := opts.raw
  let mut cfg := init
  for opt in stx[0].getArgs do
    let key := opt[1].getId.eraseMacroScopes
    if opt[2].isNone then
      if key == `full then cfg := { cfg with transparency := .default }
      else if key == `no_hoist then cfg := { cfg with hoist := false }
      else throwErrorAt opt "unknown eff flag"
    else
      let val := opt[2][1]
      if key == `unfoldVal then
        let name ← realizeGlobalConstNoOverloadWithInfo val
        cfg := { cfg with unfoldValues := cfg.unfoldValues.push name }
      else
        let some n := val.isNatLit? | throwErrorAt opt "expected number"
        if key == `steps then cfg := { cfg with maxSteps := n }
        else if key == `depth then cfg := { cfg with maxDepth := n }
        else throwErrorAt opt "unknown eff option"
  let mut tree ← if stx[1].isNone then getRules else pure {}
  unless stx[2].isNone do
    for arg in stx[2][1].getSepArgs do
      let name ← realizeGlobalConstNoOverloadWithInfo arg[1]
      if arg[0].isNone then
        tree ← addNamedLemma tree name
      else cfg := { cfg with skip := cfg.skip.push name }
  return (cfg, tree)

def effTactic (opts : TSyntax ``effOpts)
    (hook : Search.Hook := Search.noHook) (init : Search.Config := {}) :
    TacticM Unit :=
  holeTactic fun hole => do
    let (cfg, tree) ← parseEffOpts opts init
    Search.solveHole hole cfg tree hook
    return []

elab &"eff" opts:effOpts : tactic => effTactic opts

end AbcDConjecture.Transcendence.Effective.Tactic

namespace AbcDConjecture.Transcendence.Effective.Tactic

open Lean Meta Elab Lean.Elab.Tactic

namespace Apply

syntax specialArg := &"eff_arrow" <|> &"eff_fst" <|> &"eff_snd" <|> &"eff_body" <|> &"eff_stop"
syntax binderTarget := ident <|> "@"
syntax targetArg := atomic("(" binderTarget " := ") term ")"
syntax spineArg := targetArg <|> specialArg <|> term:max
syntax appSrc := term:max (ppSpace colGt spineArg)*

inductive Arg where
  | value (val : Syntax)
  | named (name : Name) (val : Syntax)
  | explicit (val : Syntax)
  | arrow
  | fst
  | snd
  | body
  | stop

private def readArg (stx : Syntax) : Arg :=
  let arg := stx[0]
  if arg.getKind == ``targetArg then
    if arg[1][0].isIdent then .named arg[1][0].getId.eraseMacroScopes arg[3]
    else .explicit arg[3]
  else if arg.getKind == ``specialArg then
    match arg[0][0].getAtomVal with
    | "eff_arrow" => .arrow
    | "eff_fst" => .fst
    | "eff_snd" => .snd
    | "eff_body" => .body
    | _ => .stop
  else .value arg

structure App extends Plan where
  params : Array MVarId := #[]
  stopped : Bool := false
  deriving Inhabited

partial def ofProof (proof : Expr) : MetaM App :=
  return ← go (← inferType proof) proof #[]
where
  go (ty proof : Expr) (params : Array MVarId) : MetaM App := withIncRecDepth do
    let ty ← withDefault <| whnfCore ty
    if let some claim := claim? ty then
      return { claim, proof, result := claim.task, params }
    else if let .forallE _ t b _ := ty then
      let x ← mkFreshExprMVar t
      go (b.instantiate1 x) (mkApp proof x) (params.push x.mvarId!)
    else if let some ty ← withDefault (unfoldDefinition? ty) then
      go ty proof params
    else throwError "expected Eff, Can or Runs lemma"

def App.step (p : App) (elim : Elim) (result : Expr) : App :=
  { p with steps := p.steps.push elim, result }

def App.spec (p : App) (scope : Scope) (x : Expr) : App :=
  p.step (.spec x) (scope.atArg x)

def App.implicitArg (p : App) (scope : Scope) : MetaM App := do
  let x ← mkFreshExprMVar scope.α
  return { p.spec scope x with params := p.params.push x.mvarId! }

def App.specTerm (p : App) (scope : Scope) (stx : Syntax) : TacticM App := do
  if stx.isOfKind ``Lean.Parser.Term.hole then return ← p.implicitArg scope
  let x ← withRef stx <| runTermElab (Term.elabTermEnsuringType stx scope.α)
    (mayPostpone := true)
  return p.spec scope x

partial def applyArg (p : App) (arg : Arg) : TacticM App :=
  Meta.withIncRecDepth do
    if p.stopped then throwError "eff_stop must be last"
    if let .stop := arg then return { p with stopped := true }
    let A ← instantiateMVars p.result
    let shape ← view A
    match shape, arg with
    | .arrow a b, .arrow => return p.step (.arg a b) b
    | .arrow a b, _ => applyArg (p.step (.arg a b) b) arg
    | .all scope _, .value v =>
      if scope.bi.isExplicit then p.specTerm scope v
      else applyArg (← p.implicitArg scope) arg
    | .all scope _, .explicit v => p.specTerm scope v
    | .all scope _, .named n v =>
      if scope.name.eraseMacroScopes == n then p.specTerm scope v
      else applyArg (← p.implicitArg scope) arg
    | .all scope _, _ => applyArg (← p.implicitArg scope) arg
    | .both a b, .fst => return p.step (.fst a b) a
    | .both a b, .snd => return p.step (.snd a b) b
    | .ensure _ b, .body => return p.step .unensure b
    | _, _ => throwError "argument doesn't apply to{indentExpr A}"

def specialize (src : TSyntax ``appSrc) : TacticM App := do
  let p ← ofProof (← elabTermForApply src.raw[0])
  src.raw[1].getArgs.foldlM (fun p stx => withRef stx <| applyArg p (readArg stx)) p

partial def finishForward (p : App) : MetaM App := withIncRecDepth do
  if p.stopped then return p
  match ← view (← instantiateMVars p.result) with
  | .arrow a b => finishForward (p.step (.arg a b) b)
  | .all scope _ =>
    if scope.bi.isExplicit then return p
    else finishForward (← p.implicitArg scope)
  | _ => return p

partial def finishBackward (p : App) (target : Expr) : MetaM App := do
  let target ← normalize (← instantiateMVars target)
  let checkpoint ← saveState
  let (p₁, matched) ← withTransparency .instances <| go p target
  if matched then return p₁
  checkpoint.restore
  let (p₂, true) ← withDefault (go p target)
    | throwError "failed matching eff application with{indentExpr target}"
  return p₂
where
  go (p : App) (target : Expr) : MetaM (App × Bool) := withIncRecDepth do
    let pat ← normalize (← instantiateMVars p.result)
    let checkpoint ← saveState
    if !p.params.isEmpty then
      seedMatch p.params pat target
      if ← isDefEq (← instantiateMVars pat) target then return (p, true)
      checkpoint.restore
    if ← isDefEq pat target then return (p, true)
    checkpoint.restore
    trace[EffMatch] "eff_apply tried {pat}"
    if p.stopped then return (p, false)
    match ← view pat with
    | .arrow a b => go (p.step (.arg a b) b) target
    | .all scope _ => go (← p.implicitArg scope) target
    | _ => return (p, false)

def synthParams (p : App) : MetaM Unit :=
  p.params.forM fun m => discard <| fillTC m

def appGoals (minIndex : Nat) (p : Plan) : TacticM (List MVarId) := do
  let (_, st) ← (p.mapExprM fun e => do Meta.collectMVars e; return e).run {}
  let gs ← st.result.filterM fun m => do
    if (← m.getDecl).index < minIndex then return false
    if (← m.isDelayedAssigned) || (← Term.isLetRecAuxMVar m) then return false
    unless ← m.isAssignable do throwError "cannot return goal for out-of-scope metavariable"
    m.setKind .syntheticOpaque
    return true
  return (← sortMVarIdsByIndex gs).toList

def derive (hole : Hole) (src : TSyntax ``appSrc) (backward : Bool) :
    TacticM (Expr × Evidence × List MVarId) := do
  let minIndex := (← getMCtx).mvarCounter
  let p ← specialize src
  let p ← if backward then finishBackward p hole.task else finishForward p
  synthParams p
  runTermElab (pure ())
  synthParams p
  let p : Plan ← p.toPlan.mapExprM instantiateMVars
  let some source := p.source? hole.env | throwError "eff environment mismatch"
  let mut gs := (← appGoals minIndex p).toArray
  let mut args := #[]
  for task in p.subgoals do
    let g ← hole.new (← normalize task)
    gs := gs.push g.goal
    args := args.push g.evidence
  return (p.result, p.build hole.env source args, gs.toList)

def applyBackward (hole : Hole) (src : TSyntax ``appSrc) : TacticM (List MVarId) := do
  let (_, ev, gs) ← derive hole src true
  hole.assign ev
  return gs

def applyForward (hole : Hole) (extract : List Binder) (final : Binder)
    (src : TSyntax ``appSrc) : TacticM (List MVarId) := do
  let (task, ev, gs) ← derive hole src false
  let g ← obtainFrom hole task ev extract final
  return gs ++ [g]

elab &"eff_apply " src:appSrc : tactic =>
  holeTactic fun hole => applyBackward hole src

elab pre:havePrefix " := " src:appSrc : tactic =>
  holeTactic fun hole => applyForward hole [] (readHave pre) src

elab pre:obtainPrefix " := " src:appSrc : tactic =>
  let (extract, final) := readObtain pre
  holeTactic fun hole => applyForward hole extract final src

end Apply

end AbcDConjecture.Transcendence.Effective.Tactic

namespace AbcDConjecture.Transcendence.Effective.Tactic
open Lean PrettyPrinter.Delaborator SubExpr

@[delab app.AbcDConjecture.Transcendence.Effective.Runs]
def delabRuns : Delab := do
  if ← getPPOption getPPExplicit then failure
  guard ((← getExpr).getAppNumArgs == 3)
  let skip := omission (.string "eff bookkeeping (pp.explicit true to show).")
  let op ← withAppFn <| withAppFn <| withAppFn delab
  let env ← withAppFn <| withAppFn <| withAppArg skip
  let prog ← withAppFn <| withAppArg skip
  let task ← withAppArg delab
  `($op $env $prog $task)

end AbcDConjecture.Transcendence.Effective.Tactic
