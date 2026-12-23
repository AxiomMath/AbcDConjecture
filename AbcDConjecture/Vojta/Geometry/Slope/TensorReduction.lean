/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Foliation.Algebraicity
public import AbcDConjecture.Vojta.Geometry.Slope.MultilinearForms
public import AbcDConjecture.Vojta.Geometry.Slope.TangentSlopeCriterion
public import AbcDConjecture.Vojta.Geometry.Slope.TangentTensorCriterion
import AbcDConjecture.Vojta.Geometry.Foliation.SlopeTransfer
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.Contrapose

/-!
# The tangent tensor bound from logarithmic Jacobians

The explicit tensor bound follows from the multilinear slope inequality and
local logarithmic differential comparison via the first-integrals statement.
-/

namespace AbcDConjecture.Vojta.Geometry

public theorem tensorReduction (h : SlopeInequality) (hf : Foliation.Transfer → TangentBound) :
    TensorBound := by
  intro K V k _ _ _ _ _ _ _ G τ hk hτ hj ι _ t ht g hg hunit
  let : CharZero K := charZero_of_injective_ringHom (algebraMap k K).injective
  obtain ⟨m, hm, hmin, hv⟩ := hf (foliationTransfer h) K V k G τ hk hτ hj
  have hu := h.unit m hm (hv.mono fun _ hx ↦ hx.1) 0 hmin ι t (by
    contrapose! ht
    ext d
    exact ht _) g hg
  rw [mul_zero] at hu
  apply hu
  filter_upwards [hv, hunit] with v hv hunit d hd
  exact hunit d (fun i ↦ (hv.2 _ _).mp (hd i))

end AbcDConjecture.Vojta.Geometry
