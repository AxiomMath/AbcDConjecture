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
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Sparse.WidthGeometry.Direction
import AbcDConjecture.Sparse.WidthGeometry.WeightLinear
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-! # The annihilator of the directions of a homogeneous Newton polytope -/

namespace AbcDConjecture.Sparse

/-- On a homogeneous support of maximal affine dimension only constant weights
are constant on all its exponents. -/
public theorem weight_constant_of_homogeneous {n D : ℕ}
    {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R) (hf : f.IsHomogeneous D)
    (hdim : newtonDim f = n - 1) (w : Fin n → ℤ)
    (hw : ∃ c : ℤ, ∀ e ∈ f.support, Finsupp.weight w e = c) :
    ∃ a : ℤ, ∀ i, w i = a := by
  cases n with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i⟩
  | succ n =>
    let S := exponentPoint ℝ '' (f.support : Set (Fin (n + 1) →₀ ℕ))
    let V := vectorSpan ℝ (newtonPolytope f)
    let A := weightLinear (fun _ : Fin (n + 1) ↦ 1)
    have hVA : V ≤ A.ker := by
      change vectorSpan ℝ (convexHull ℝ S) ≤ A.ker
      refine (vectorSpan_convexHull_le_ker_iff S A).2 ⟨(D : ℝ), ?_⟩
      rintro _ ⟨e, he, rfl⟩
      have hdeg := hf.degree_eq_sum_deg_support he
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum] at hdeg
      simpa [A, weightLinear_apply, exponentPoint] using congrArg (fun k : ℕ ↦ (k : ℝ)) hdeg.symm
    have hAunit (i : Fin (n + 1)) : A (Pi.single i (1 : ℝ)) = 1 := by
      simp [A, weightLinear_single]
    have hArange : A.range = ⊤ := by
      apply LinearMap.range_eq_top.mpr
      intro y
      exact ⟨y • Pi.single 0 (1 : ℝ), by rw [map_smul, hAunit, smul_eq_mul, mul_one]⟩
    have hAdim : Module.finrank ℝ A.ker = n := by
      have hrank := A.finrank_range_add_finrank_ker
      rw [hArange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrank
      omega
    have hVdim : Module.finrank ℝ V = n := by simpa [newtonDim, V] using hdim
    have hV : V = A.ker := Submodule.eq_of_le_of_finrank_eq hVA (hVdim.trans hAdim.symm)
    obtain ⟨c, hc⟩ := hw
    have hVL : V ≤ (weightLinear w).ker := vectorSpan_le_ker_weightLinear f w hc
    refine ⟨w 0, fun i ↦ ?_⟩
    have hdiff : Pi.single i (1 : ℝ) - Pi.single 0 (1 : ℝ) ∈ V := by
      rw [hV, LinearMap.mem_ker, map_sub, hAunit, hAunit, sub_self]
    have hz := LinearMap.mem_ker.mp (hVL hdiff)
    rw [map_sub, weightLinear_single, weightLinear_single] at hz
    exact Int.cast_injective (sub_eq_zero.mp hz)

end AbcDConjecture.Sparse
