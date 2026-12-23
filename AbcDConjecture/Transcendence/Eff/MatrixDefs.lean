/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.AlgDefs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Defs

/-! # Effectiveness: matrices, units, ZMod representations -/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Effective

universe u v w
variable {m : Type u} {n : Type v} {R : Type w} [ERep m] [ERep n] [ERep R]

/-- Matrices are represented by evaluation on a pair of indices. -/
@[reducible] instance repMatrix : ERep (Matrix m n R) :=
  @repFun m (fun _ => n → R) _ _

instance repUnits [Monoid R] : ERep Rˣ :=
  .via fun x => (x.val, x.inv)

instance repZMod : ∀ N : ℕ, ERep (ZMod N)
  | 0 => repInt
  | N+1 => repFin (N+1)

example [DecidableEq n] [Fintype n] [CommRing R] :
    ERep (Matrix.GeneralLinearGroup n R) := inferInstance

end AbcDConjecture.Transcendence.Effective
