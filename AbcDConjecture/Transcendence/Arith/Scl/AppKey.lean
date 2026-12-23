/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public meta import Lean.Meta.Basic

/-! # Canonical representatives of definitionally equal applications -/

namespace AbcDConjecture.Transcendence.Arith.Scl.AppKey
public meta section
open Lean Meta

structure State where
  masks : Std.HashMap Expr (Array Bool) := ∅
  keys : Std.HashMap Expr UInt64 := ∅
  deriving Inhabited

private def headType? (f : Expr) (vars : List Expr := []) : MetaM (Option Expr) := do
  match f with
  | .const n _ => return some (← getConstInfo n).type
  | .fvar x => return ((← getLCtx).find? x).map (·.type)
  | .bvar i => return vars[i]?
  | _ => return none

private partial def propLike (vars : List Expr) (t : Expr) : MetaM Bool := do
  let t := t.consumeMData
  if let .forallE _ d b _ := t then
    return ← propLike (d :: vars) b
  let some type ← headType? t.getAppFn vars | return false
  let mut ty := type
  for _ in [:t.getAppNumArgs] do
    if !ty.isForall then return false
    ty := ty.bindingBody!
  return ty.consumeMData == mkSort .zero

private def mask (f : Expr) : StateT State MetaM (Array Bool) := do
  if let some a := (← get).masks[f]? then return a
  let some type ← headType? f | return #[]
  let mut vars := []
  let mut a := #[]
  let mut ty := type
  while let .forallE _ d b bi := ty.consumeMData do
    a := a.push (← if bi.isExplicit then pure (!(← propLike vars d)) else pure false)
    vars := d :: vars
    ty := b
  let res := a
  modify fun s => { s with masks := s.masks.insert f res }
  return res

partial def key (e : Expr) : StateT State MetaM UInt64 := do
  if let some k := (← get).keys[e]? then return k
  checkSystem "AppKey"
  let k ← step e
  modify fun s => { s with keys := s.keys.insert e k }
  return k
where
  step (e : Expr) : StateT State MetaM UInt64 := do
    match e with
    | .app .. =>
      let f := e.getAppFn
      let visible ← mask f
      let mut h ← key f
      let mut i := 0
      for x in e.getAppArgs do
        if visible[i]?.getD true then h := mixHash h (← key x)
        i := i + 1
      return h
    | .forallE _ a b _ | .lam _ a b _ =>
      return mixHash (← key a) (← key b)
    | .letE _ _ v b _ =>
      return mixHash (← key v) (← key b)
    | .const n _ => return hash n
    | .mdata _ x => key x
    | .proj _ i x => return mixHash (hash i) (← key x)
    | _ => return hash e

structure CanonState where
  state : State := {}
  buckets : Std.HashMap UInt64 (List Expr) := ∅
  deriving Inhabited

def canon (e : Expr) : StateT CanonState MetaM Expr := fun ⟨state, buckets⟩ => do
  let (k, st) ← key e state
  let xs := buckets.getD k []
  if let some x := xs.find? (· == e) then return (x, ⟨st, buckets⟩)
  if let some x ← xs.findM? (isDefEq e) then return (x, ⟨st, buckets⟩)
  return (e, ⟨st, buckets.insert k (e :: xs)⟩)

end
end AbcDConjecture.Transcendence.Arith.Scl.AppKey
