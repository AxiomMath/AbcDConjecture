/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-! # Annihilators of directions of convex hulls -/

namespace AbcDConjecture.Sparse

/-- A linear map vanishes on the directions of a convex hull exactly when it is constant
on the generating set. -/
public theorem vectorSpan_convexHull_le_ker_iff
    {K V U : Type*} [Ring K] [PartialOrder K] [AddCommGroup V] [AddCommGroup U]
    [Module K V] [Module K U] (S : Set V) (L : V →ₗ[K] U) :
    vectorSpan K (convexHull K S) ≤ L.ker ↔ ∃ c : U, ∀ x ∈ S, L x = c := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  constructor
  · intro h
    obtain hS | ⟨y, hy⟩ := S.eq_empty_or_nonempty
    · exact ⟨0, by simp [hS]⟩
    · refine ⟨L y, fun x hx ↦ sub_eq_zero.mp ?_⟩
      rw [← map_sub]
      exact h (vsub_mem_vectorSpan K hx hy)
  · rintro ⟨c, hc⟩
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change L (x - y) = 0
    simp [hc x hx, hc y hy]

end AbcDConjecture.Sparse
