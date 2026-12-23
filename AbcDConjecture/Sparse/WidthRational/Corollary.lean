/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Width.Forms
public import AbcDConjecture.Sparse.WidthGeometry.PolyPositive
public import AbcDConjecture.Sparse.WidthRational.ChartTerms
public import AbcDConjecture.Sparse.WidthRational.LiftGeometry
public import AbcDConjecture.Sparse.WidthRational.LiftWidth
public import AbcDConjecture.Sparse.WidthRational.Points
public import AbcDConjecture.Sparse.WidthRational.Primitive
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Basic

/-! # Sparse power equations in rational numbers -/

namespace AbcDConjecture.Sparse

/-- Finiteness assertion of Remark 3: affine width controls nondegenerate rational solutions
after a fixed power substitution. -/
public theorem finite_rationalPowerPoints {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hm : 3 ≤ f.support.card) (hdim : newtonDim f = n) :
    (∀ d : ℕ, 0 < d → cornerCount f * (f.support.card - 1).choose 2 < d * polyWidth f →
      (rationalPowerPoints f d).Finite) ∧
    ∀ d : ℕ, cornerCount f * (f.support.card - 1).choose 2 < d →
      (rationalPowerPoints f d).Finite := by
  classical
  suffices main : ∀ d : ℕ, 0 < d → cornerCount f * (f.support.card - 1).choose 2 <
      d * polyWidth f → (rationalPowerPoints f d).Finite by
    refine ⟨main, fun d hd ↦ main d (Nat.zero_lt_of_lt hd) (hd.trans_le ?_)⟩
    have hn : 0 < n := by
      by_contra! h
      have : n = 0 := by omega
      subst n
      have := Finset.card_le_one_of_subsingleton f.support
      omega
    exact Nat.le_mul_of_pos_right d (polyWidth_pos f hn hdim)
  intro d hd hW
  obtain ⟨hinj, hsupp, _, hhom⟩ := powerHomogenize_terms f hd
  obtain ⟨hdim', hk⟩ := powerHomogenize_geometry f hd
  have hcard : (powerHomogenize d f).support.card = f.support.card := by
    rw [hsupp, Finset.card_image_of_injective _ (hinj _)]
  have hfinite := finite_sparse_width (powerHomogenize d f) hhom (hcard ▸ hm)
    (by simpa [hdim] using hdim') (by rwa [hk, hcard, formWidth_powerHomogenize f hd])
  let chart (x : Fin (n + 1) → ℤ) (i : Fin n) : ℚ := (x i.succ : ℚ) / x 0
  apply (hfinite.image chart).subset
  intro r hr
  obtain ⟨x, ⟨hxpos, hxprim, hxcoord⟩, _⟩ := existsUnique_primitive_chart r
  have hx0 : (x 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxpos.ne'
  have hpartial (I : Finset (Fin n →₀ ℕ)) (hI : I ⊆ f.support) :
      (MvPolynomial.eval x (partialForm (powerHomogenize d f)
        (I.image (liftExponent f.totalDegree d))) : ℚ) =
      (x 0 : ℚ) ^ (d * f.totalDegree) *
        MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) (partialForm f I) := by
    change (Int.castRingHom ℚ) (MvPolynomial.eval x _) = _
    rw [MvPolynomial.eval₂_comp]
    simpa only [hxcoord, Int.coe_castRingHom, Function.comp_def] using
      eval₂_powerHomogenize_partial (Int.castRingHom ℚ) f hd (fun i ↦ (x i : ℚ)) hx0 I hI
  refine ⟨x, ⟨hxprim, ?_, ?_⟩, (funext hxcoord).symm⟩
  · have h := hpartial _ (Finset.Subset.refl f.support)
    rw [← hsupp, partialForm, ← MvPolynomial.as_sum, partialForm, ← MvPolynomial.as_sum,
      hr.1, mul_zero] at h
    exact_mod_cast h
  · intro J hJne hJ
    rw [hsupp] at hJ
    obtain ⟨I, hI, rfl⟩ := Finset.subset_image_iff.mp hJ.subset
    have hne := hr.2 I (Finset.image_nonempty.mp hJne) ((Finset.image_ssubset_image (hinj _)).mp hJ)
    intro hzero
    have h := hpartial I hI
    rw [hzero, Int.cast_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ hx0) hne) h.symm

end AbcDConjecture.Sparse
