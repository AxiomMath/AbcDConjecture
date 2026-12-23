/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton

/-! # Corner count versus term count -/

namespace AbcDConjecture.Sparse

/-- Preparatory fact for Theorem 5: corners are supported and there are at most as many
as monomials. -/
public theorem corners_le_terms {ι R : Type*}
    [CommSemiring R] (f : MvPolynomial ι R) :
    (newtonPolytope f).extremePoints ℝ ⊆ exponentPoint ℝ '' (f.support : Set (ι →₀ ℕ)) ∧
      cornerCount f ≤ f.support.card := by
  have h : (newtonPolytope f).extremePoints ℝ ⊆
      exponentPoint ℝ '' (f.support : Set (ι →₀ ℕ)) := extremePoints_convexHull_subset
  refine ⟨h, ?_⟩
  calc
    cornerCount f ≤ (exponentPoint ℝ '' (f.support : Set (ι →₀ ℕ))).ncard :=
      Set.ncard_le_ncard h (f.support.finite_toSet.image _)
    _ ≤ (f.support : Set (ι →₀ ℕ)).ncard := Set.ncard_image_le f.support.finite_toSet
    _ = f.support.card := Set.ncard_coe_finset _

end AbcDConjecture.Sparse
