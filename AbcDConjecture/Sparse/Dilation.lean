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
public import AbcDConjecture.Sparse.WidthRational.Corollary
public import AbcDConjecture.Sparse.WidthRational.Points
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Ring.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-! # Remark 3: dilation of support and the threshold for rational power points -/

namespace AbcDConjecture.Sparse

private theorem weightSpread_expand {n d : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin n) R) (hd : 0 < d) (w : Fin n → ℤ) :
    weightSpread (MvPolynomial.expand d f).support (Finsupp.weight w) =
      d * weightSpread f.support (Finsupp.weight w) := by
  classical
  have htoNat (a : ℤ) : ((d : ℤ) * a).toNat = d * a.toNat := by
    apply Int.natCast_inj.mp
    simp only [Int.natCast_mul, Int.ofNat_toNat, mul_max_of_nonneg _ _ (Int.natCast_nonneg d),
      mul_zero]
  simp only [weightSpread, MvPolynomial.support_expand f hd.ne', Finset.sup_image,
    Function.comp_def, map_nsmul, Int.nsmul_eq_mul, ← mul_sub, htoNat, Finset.mul_sup₀]

/-- Remark 3. Power substitution scales width; the scaled threshold controls rational points. -/
public theorem affine_width_power_substitution {n : ℕ}
    (d : ℕ) (hd : 0 < d) :
    (∀ {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R),
      polyWidth (MvPolynomial.expand d f) = d * polyWidth f) ∧
    ∀ (f : MvPolynomial (Fin n) ℤ), 3 ≤ f.support.card → newtonDim f = n →
      (cornerCount f * (f.support.card - 1).choose 2 < d * polyWidth f →
        (rationalPowerPoints f d).Finite) ∧
      (cornerCount f * (f.support.card - 1).choose 2 < d → (rationalPowerPoints f d).Finite) := by
  constructor
  · intro R _ f
    let S : Set ℕ := {z | ∃ w : Fin n → ℤ, w ≠ 0 ∧ weightSpread f.support (Finsupp.weight w) = z}
    have hS : {z : ℕ | ∃ w : Fin n → ℤ, w ≠ 0 ∧
        weightSpread (MvPolynomial.expand d f).support (Finsupp.weight w) = z} =
        (d * ·) '' S := by
      simp only [weightSpread_expand f hd]
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
    unfold polyWidth
    rw [hS]
    change sInf ((d * ·) '' S) = d * sInf S
    by_cases h : S.Nonempty
    · have hmin : d * sInf S ∈ (d * ·) '' S := ⟨_, Nat.sInf_mem h, rfl⟩
      refine le_antisymm (Nat.sInf_le hmin) (le_csInf ⟨_, hmin⟩ ?_)
      rintro _ ⟨a, ha, rfl⟩
      exact Nat.mul_le_mul_left d (Nat.sInf_le ha)
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty, Nat.sInf_empty, Nat.mul_zero]
  · intro f hm hdim
    obtain ⟨hwidth, hdegree⟩ := finite_rationalPowerPoints f hm hdim
    exact ⟨hwidth d hd, hdegree d⟩

end AbcDConjecture.Sparse
