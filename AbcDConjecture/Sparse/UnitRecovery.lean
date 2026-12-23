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
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import AbcDConjecture.Sparse.WidthGeometry.Direction
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

/-! # Recovering rational unit coordinates for the uniform bound in Remark 3 -/

namespace AbcDConjecture.Sparse

/-- For a full-dimensional Newton polytope, a common nonzero absolute value of the supported
monomials forces every coordinate to be a sign. This is the unit-recovery step in Remark 3. -/
public theorem signs_of_constant_monomial_abs {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hdim : newtonDim f = n) (r : Fin n → ℚ)
    (q : ℚ) (hq : q ≠ 0) (he : ∀ e ∈ f.support, |∏ i, r i ^ e i| = |q|) :
    ∀ i, r i = 1 ∨ r i = -1 := by
  have htop : vectorSpan ℝ (newtonPolytope f) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [newtonDim] using hdim)
  have vanish (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
      (hc : ∀ e ∈ f.support, L (exponentPoint ℝ e) = c) (x : Fin n → ℝ) : L x = 0 := by
    have hker : vectorSpan ℝ (newtonPolytope f) ≤ L.ker := by
      refine (vectorSpan_convexHull_le_ker_iff _ L).2 ⟨c, ?_⟩
      rintro _ ⟨e, he', rfl⟩
      exact hc e he'
    rw [htop] at hker
    exact hker Submodule.mem_top
  have hr (i : Fin n) : r i ≠ 0 := by
    intro hi
    have hz (e : Fin n →₀ ℕ) (hmem : e ∈ f.support) : e i = 0 := by
      by_contra hne
      have hprod : (∏ j, r j ^ e j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, zero_pow hne])
      exact hq (by simpa [hprod, eq_comm] using he e hmem)
    have hcoord (e : Fin n →₀ ℕ) (hmem : e ∈ f.support) :
        (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) (exponentPoint ℝ e) = 0 := by
      simp [exponentPoint, hz e hmem]
    have hzero := vanish (LinearMap.proj i) 0 hcoord (Pi.single i 1)
    simp at hzero
  let w (i : Fin n) : ℝ := Real.log |(r i : ℝ)|
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, w i • LinearMap.proj i
  have hL (e : Fin n →₀ ℕ) (hmem : e ∈ f.support) :
      L (exponentPoint ℝ e) = Real.log |(q : ℝ)| := by
    have hprod : (∏ i, |(r i : ℝ)| ^ e i) = |(q : ℝ)| := by
      simpa only [Rat.cast_abs, Rat.cast_prod, Rat.cast_pow, Finset.abs_prod, abs_pow] using
        congrArg (fun a : ℚ ↦ (a : ℝ)) (he e hmem)
    have hpow (i : Fin n) : |(r i : ℝ)| ^ e i ≠ 0 :=
      pow_ne_zero _ (abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (hr i)))
    calc
      L (exponentPoint ℝ e) = ∑ i, Real.log (|(r i : ℝ)| ^ e i) := by
        simp [L, w, exponentPoint, smul_eq_mul, Real.log_pow, mul_comm]
      _ = Real.log (∏ i, |(r i : ℝ)| ^ e i) := (Real.log_prod fun i _ ↦ hpow i).symm
      _ = Real.log |(q : ℝ)| := congrArg Real.log hprod
  intro i
  have hw : w i = 0 := by
    simpa [L, smul_eq_mul, Pi.single_apply, mul_ite] using
      vanish L (Real.log |(q : ℝ)|) hL (Pi.single i 1)
  have habs : |(r i : ℝ)| = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (abs_pos.mpr (Rat.cast_ne_zero.mpr (hr i))) hw
  exact eq_or_eq_neg_of_abs_eq (by exact_mod_cast habs)

end AbcDConjecture.Sparse
