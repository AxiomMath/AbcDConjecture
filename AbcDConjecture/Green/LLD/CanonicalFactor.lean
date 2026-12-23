/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
/-
Assembled by AxiomProver.
-/
/- Ported with adaptations from ProjectVD, VD/MathlibSubmitted/CanonicalFactor.lean,
   commit 5606b50ee6348c502410a0526be26e0dac7a1bc2. -/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.CanonicalDecomposition

/-!
# The logarithmic derivative of a canonical factor

This file gives a formula and an interior bound for the logarithmic derivative of the disk
canonical factor.
-/

public section

namespace AbcDConjecture.Green.LLD

open Complex Metric Set

open scoped ComplexConjugate

/-!
## The Logarithmic Derivative of the Canonical Factor
-/

/-- The logarithmic derivative of the canonical factor, away from its zero and pole. -/
private theorem logDeriv_canonicalFactor {R : ℝ} {w z : ℂ} (hR : R ≠ 0) (h₁z : z ≠ w)
    (h₂z : R ^ 2 - conj w * z ≠ 0) :
    logDeriv (canonicalFactor R w) z = -((z - w)⁻¹ + conj w / (R ^ 2 - conj w * z)) := by
  have h₁ : HasDerivAt (fun x : ℂ ↦ R ^ 2 - conj w * x) (-conj w) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj w)).const_sub ((R : ℂ) ^ 2)
  have h₂ : HasDerivAt (fun x : ℂ ↦ R * (x - w)) (R * 1) z :=
    ((hasDerivAt_id z).sub_const w).const_mul _
  have h₃ : (R : ℂ) * (z - w) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hR) (sub_ne_zero.2 h₁z)
  rw [canonicalFactor_def,
    logDeriv_fun_div z h₂z h₃ h₁.differentiableAt h₂.differentiableAt,
    logDeriv_const_mul z _ (Complex.ofReal_ne_zero.2 hR)]
  have h₄ : HasDerivAt (· - w) 1 z := by
    simpa using (hasDerivAt_id z).sub_const w
  rw [logDeriv_apply, logDeriv_apply, h₁.deriv, h₄.deriv, neg_div]
  field_simp [sub_ne_zero.2 h₁z]
  ring

/--
Norm bound for the logarithmic derivative of the canonical factor on interior circles: for `‖w‖ < R`
and `‖z‖ = r < R`, we have `‖logDeriv (canonicalFactor R w) z‖ ≤ ‖z - w‖⁻¹ + (R - r)⁻¹`.
-/
theorem norm_logDeriv_canonicalFactor_le {R r : ℝ} {w z : ℂ}
    (hw : ‖w‖ < R) (hz : ‖z‖ = r) (hr : r < R) :
    ‖logDeriv (canonicalFactor R w) z‖ ≤ ‖z - w‖⁻¹ + (R - r)⁻¹ := by
  have hr₀ : 0 ≤ r := hz ▸ norm_nonneg z
  have hR : 0 < R := lt_of_le_of_lt hr₀ hr
  rcases eq_or_ne z w with rfl | h₁z
  · rw [logDeriv_apply, canonicalFactor_apply_self, div_zero, norm_zero]
    exact add_nonneg (inv_nonneg.2 (norm_nonneg _)) (inv_nonneg.2 (by linarith))
  · have h₂z : (R : ℂ) ^ 2 - conj w * z ≠ 0 := by
      intro hcon
      have h₁ : ‖((R : ℂ) ^ 2)‖ = ‖conj w * z‖ := by rw [sub_eq_zero.1 hcon]
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
        Complex.norm_conj, hz] at h₁
      nlinarith
    rw [logDeriv_canonicalFactor hR.ne' h₁z h₂z, norm_neg]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_inv]
    gcongr
    -- ‖conj w / (R² - conj w * z)‖ ≤ (R - r)⁻¹
    rw [norm_div, Complex.norm_conj]
    have hD : R ^ 2 - ‖w‖ * r ≤ ‖(R : ℂ) ^ 2 - conj w * z‖ := by
      have h₁ := norm_sub_norm_le ((R : ℂ) ^ 2) (conj w * z)
      rwa [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_mul,
        Complex.norm_conj, hz] at h₁
    have hD₀ : 0 < R ^ 2 - ‖w‖ * r := by nlinarith [norm_nonneg w]
    calc ‖w‖ / ‖(R : ℂ) ^ 2 - conj w * z‖
        ≤ ‖w‖ / (R ^ 2 - ‖w‖ * r) := by gcongr
      _ ≤ (R - r)⁻¹ := by
          rw [← one_div, div_le_div_iff₀ hD₀ (by linarith)]
          nlinarith [norm_nonneg w]

end AbcDConjecture.Green.LLD
