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
public import Mathlib.LinearAlgebra.Pi
import AbcDConjecture.Sparse.WidthGeometry.Direction

/-! # Integer weights as linear functionals on real exponent points -/

namespace AbcDConjecture.Sparse

variable {ι R : Type*} [Fintype ι]

/-- The real linear functional that computes the dot product with an integer weight vector. -/
public noncomputable def weightLinear (w : ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, (w i : ℝ) • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)

/-- Coordinate formula for the weight functional. -/
public theorem weightLinear_apply (w : ι → ℤ) (x : ι → ℝ) :
    weightLinear w x = ∑ i, (w i : ℝ) * x i := by
  simp [weightLinear, smul_eq_mul]

/-- At exponent points the real functional agrees with the integer weight. -/
public theorem weightLinear_exponentPoint (w : ι → ℤ) (e : ι →₀ ℕ) :
    weightLinear w (exponentPoint ℝ e) = (Finsupp.weight w e : ℝ) := by
  simp [weightLinear_apply, Finsupp.weight_eq_sum, exponentPoint, mul_comm]

/-- At a coordinate unit vector the functional takes the value of that coordinate of `w`. -/
public theorem weightLinear_single [DecidableEq ι] (w : ι → ℤ) (i : ι) :
    weightLinear w (Pi.single i (1 : ℝ)) = (w i : ℝ) := by
  simp [weightLinear_apply, Pi.single_apply, mul_ite]

/-- Constancy of the integer weights on the support makes their real linear extension vanish
on the entire space of directions. -/
public theorem vectorSpan_le_ker_weightLinear [CommSemiring R] (f : MvPolynomial ι R)
    (w : ι → ℤ) {c : ℤ} (hc : ∀ e ∈ f.support, Finsupp.weight w e = c) :
    vectorSpan ℝ (newtonPolytope f) ≤ (weightLinear w).ker := by
  refine (vectorSpan_convexHull_le_ker_iff _ _).2 ⟨(c : ℝ), ?_⟩
  rintro _ ⟨e, he, rfl⟩
  rw [weightLinear_exponentPoint, hc e he]

end AbcDConjecture.Sparse
