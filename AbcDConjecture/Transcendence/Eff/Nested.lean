/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.Tactic

/-! # Nested nonuniform reasoning in algorithm proofs

An effective subproblem may use the solutions available in its ambient environment.
-/

public section

namespace AbcDConjecture.Transcendence.Effective.Tactic

open Lean Meta Elab Tactic

meta def envDepth : Expr → Nat
  | .app (.app f s) _ => if f.isConstOf ``envMore then envDepth s + 1 else 0
  | _ => 0

meta def currentEnv : MetaM Expr := do
  let mut env := mkConst ``envNil
  let mut depth := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (.runs s _ _) := claim? d.type | continue
    let n := envDepth s
    if depth ≤ n then
      env := s
      depth := n
  return env

elab &"eff_nested" : tactic => do
  liftMetaTactic1 fun goal => goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let some (.can A) ← reduceClaim? ty | throwError "expected Can or Eff goal"
    let env ← currentEnv
    let slot ← mkSlot
    let h ← mkHole env slot A (← goal.getTag)
    setProof goal (mkApp4 (mkConst ``Runs.can) env (mkMVar slot) A (mkMVar h.goal))
    return h.goal

example : Can (ALL A : ETask, A ⟶ₑ ensureE (Can A) A) := by
  eff_intro A _
  eff_split
  · eff
  · eff_nested
    eff

end AbcDConjecture.Transcendence.Effective.Tactic
