/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Order.Filter.Basic
public meta import Lean.Elab.Tactic.Basic

/-!
# Eventual properties of a filter

Finitely many eventual conditions on a filter hold simultaneously on the intersection of their
corresponding filter sets.
-/

namespace AbcDConjecture.Transcendence.Shared.GenericPoint

public section

open Filter

universe u

namespace Internal

@[expose] section

structure Event {α : Type u} (l : Filter α) where
  predicate : α → Prop
  proof : l.Eventually predicate

variable {α : Type u} {l : Filter α}

abbrev Event.merge (left right : Event l) : Event l where
  predicate i := left.predicate i ∧ right.predicate i
  proof := left.proof.and right.proof

abbrev Event.empty : Event l where
  predicate _ := True
  proof := Eventually.of_forall (fun _ => True.intro)

structure At (events : Event l) (i : α) : Prop where
  holds : events.predicate i

theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal

meta section

open Lean Meta Elab Tactic
open Internal

structure Generic where
  α : Expr
  filter : Expr
  i : Expr
  marker : Expr
  universeLevel : Level
  outer : MVarId

def getGenericPoints : MetaM (Array Generic) := do
  let mut gs := #[]
  for decl in ← getLCtx do
    if decl.kind == .implDetail then
      let tp := decl.type.consumeMData
      if tp.isAppOfArity ``Internal.At 4 then
        let events := tp.getArg! 2
        unless events.isAppOfArity ``Event.merge 4 do continue
        let .mvar m := events.getArg! 2 | continue
        let d ← m.getDecl
        unless d.lctx.isSubPrefixOf (← getLCtx) do continue
        unless d.type.isAppOfArity ``Event 2 do continue
        let u := d.type.getAppFn.constLevels!.head!
        gs := gs.push ⟨d.type.getArg! 0, d.type.getArg! 1, tp.getArg! 3, decl.toExpr, u, m⟩
  return gs

private def asEventually (ty : Expr) : MetaM (Level × Expr × Expr × Expr) := do
  let some e ← whnfUntil ty ``Filter.Eventually
    | throwError "Expected an `∀ᶠ` proposition, got{indentExpr ty}"
  return (e.getAppFn.constLevels!.head!, e.getArg! 0, e.getArg! 2, e.getArg! 1)

private def assign (goal : MVarId) (val : Expr) : MetaM Unit := do
  unless ← isDefEqD (← goal.getType) (← inferType val) do
    throwError "Unexpected type in generic_point; did the local context change?"
  unless ← goal.isAssignable do
    throwError "Cannot assign in generic_point; in temporary metavariable context?"
  if ← goal.isAssignedOrDelayedAssigned then
    throwError "Already assigned in generic_point"
  unless ← goal.checkedAssign val do
    throwError "Failed assigning in generic_point; check scope and dependencies"

private partial def tree (merge : Expr) (slots : Array Expr) (lo hi : Nat) : Expr :=
  if hi ≤ lo + 1 then slots[lo]!
  else
    let mid := (lo + hi) / 2
    mkApp2 merge (tree merge slots lo mid) (tree merge slots mid hi)

private def allocate (u : Level) (α l : Expr) (n : Nat) :
    MetaM (MVarId × Expr × MetaM Unit) := do
  unless 1 ≤ n && n ≤ 4096 do
    throwError "Number of generic_point slots must be between 1 and 4096"
  let merge := mkApp2 (mkConst ``Event.merge [u]) α l
  let ty := mkApp2 (mkConst ``Event [u]) α l
  let empty := mkApp2 (mkConst ``Event.empty [u]) α l
  let slots ← (Array.range n).mapM fun _ => mkFreshExprSyntheticOpaqueMVar ty
  let anchor ← mkFreshExprSyntheticOpaqueMVar ty
  let root := mkApp2 merge anchor <| tree merge slots 0 slots.size
  let finalize := do
    for s in slots.push anchor do
      unless ← s.mvarId!.isAssignedOrDelayedAssigned do
        s.mvarId!.withContext do
          assign s.mvarId! empty
  return (anchor.mvarId!, root, finalize)

def startGeneric (goal : MVarId) (name : Name) (n : Nat := 64) :
    MetaM (Generic × MVarId × MetaM Unit) :=
  goal.withContext do
    let (u, α, l, p) ← asEventually (← goal.getType)
    let (anchor, events, finalize) ← allocate u α l n
    withLocalDeclD name α fun i => do
      let ty := mkApp4 (mkConst ``Internal.At [u]) α l events i
      withLocalDecl (← mkFreshUserName `genericMarker) .default ty
          (kind := .implDetail) fun marker => do
        let sub ← mkFreshExprSyntheticOpaqueMVar ((mkApp p i).headBeta) (← goal.getTag)
        let k ← mkLambdaFVars #[i, marker] sub
        assign goal <| mkApp5 (mkConst ``enter [u]) α l p events k
        return (⟨α, l, i, marker, u, anchor⟩, sub.mvarId!, finalize)

namespace Generic

private partial def unused? (events proof : Expr) :
    MetaM (Option (MVarId × Expr)) := do
  if events.isAppOfArity ``Event.merge 4 then
    checkSystem "generic_point"
    if let some result ← unused? (events.getArg! 2) (.proj ``And 0 proof) then
      return some result
    unused? (events.getArg! 3) (.proj ``And 1 proof)
  else
    if let .mvar m := events then
      if !(← m.isAssignedOrDelayedAssigned) then return some (m, proof)
    return none

private def slot (g : Generic) : MetaM (MVarId × Expr) := do
  let decl ← g.marker.fvarId!.getDecl
  let tp := decl.type.consumeMData
  unless tp.isAppOfArity ``Internal.At 4 do throwError "Missing generic_point marker"
  let events := tp.getArg! 2
  unless events.isAppOfArity ``Event.merge 4 &&
         events.getArg! 2 == mkMVar g.outer && tp.getArg! 3 == g.i do
    throwError "Malformed generic_point marker"
  let proof := Expr.proj ``And 1 (.proj ``Internal.At 0 g.marker)
  let some result ← unused? (events.getArg! 3) proof
    | throwError "No generic_point slots available. Out of scope, altered context \
        (e.g., cases on outer variables), or need larger explicit limit?"
  unless (← result.1.getDecl).lctx.isSubPrefixOf (← getLCtx) do
    throwError "generic_point context mismatch"
  return result

def outerLCtx (g : Generic) : MetaM LocalContext := do
  return (← g.outer.getDecl).lctx

def inOuterCtx {m : Type → Type} [Monad m] [MonadControlT MetaM m]
    {α : Type}
    (g : Generic) (x : m α) : m α :=
  g.outer.withContext x

def mkEventually (g : Generic) (p : Expr) : Expr :=
  mkApp3 (mkConst ``Filter.Eventually [g.universeLevel]) g.α p g.filter

def takeEvent (g : Generic) (h : Expr) : MetaM Expr := do
  let (_, α, l, p) ← asEventually (← inferType h)
  unless (← isDefEqD g.α α) && (← isDefEqD g.filter l) do
    throwError "generic_point: filter mismatch"
  let (m, fact) ← slot g
  let us := [g.universeLevel]
  let event := mkApp4 (mkConst ``Event.mk us) α l p h
  assign m event
  return ← mkExpectedTypeHint
    (mkApp6 (mkConst ``here us) α l p h g.i fact)
    ((mkApp p g.i).headBeta)

private def freshPredicate (g : Generic) : MetaM Expr :=
  mkFreshExprMVar (mkForall `i .default g.α (mkSort .zero))

def liftProp (g : Generic) (q : Expr) : MetaM Expr := do
  unless ← isProp q do throwError "Expected a proposition"
  let p ← g.inOuterCtx (g.freshPredicate)
  unless (← isDefEqD (mkApp p g.i) q) && (← p.mvarId!.isAssigned) do
    throwError "Could not lift proposition out of generic_point scope (local dependency?)"
  instantiateMVars p

end Generic

private def resolveGeneric (id : Syntax) : TermElabM Generic := do
  if let some x := (← getLCtx).findFromUserName? id.getId then
    if let some g := (← getGenericPoints).find? (fun g => g.i == x.toExpr) then
      return g
  throwErrorAt id "Expected generic point from enclosing generic_point (check context)"

open Lean.Parser.Tactic

syntax (name := genericPoint) "generic_point " (num ppSpace)? ident " => " tacticSeq : tactic

@[tactic genericPoint, incremental]
def evalGenericPoint : Tactic := fun stx =>
  focusAndDone do
    let id := stx[2]
    let n := if stx[1].isNone then 64 else stx[1][0].isNatLit?.getD 64
    let (g, sub, finalize) ← startGeneric (← getMainGoal) id.getId n
    setGoals [sub]
    sub.withContext do
      Term.addLocalVarInfo id g.i
    Term.withNarrowedArgTacticReuse 4 evalTactic stx
    finalize

elab:max "event_here " id:ident ppSpace h:term:max : term => do
  let g ← resolveGeneric id
  let hx ← g.inOuterCtx do
    let p ← g.freshPredicate
    Term.elabTermEnsuringType h (some <| g.mkEventually p)
  g.takeEvent hx

elab "it_suffices_eventually " id:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let g ← resolveGeneric id
  let p ← g.liftProp (← goal.getType)
  let h ← g.inOuterCtx (mkFreshExprSyntheticOpaqueMVar (g.mkEventually p))
  assign goal (← g.takeEvent h)
  replaceMainGoal [h.mvarId!]

end

end

end AbcDConjecture.Transcendence.Shared.GenericPoint
