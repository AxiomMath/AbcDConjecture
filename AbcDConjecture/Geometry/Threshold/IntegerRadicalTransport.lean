/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.SetTheory.Cardinal.Finite

/-! # Transporting a primitive coordinate radical to the actual field of descent -/

namespace AbcDConjecture.Threshold

open IsDedekindDomain NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {ι : Type} [Fintype ι]

private theorem valuations_constant_iff (x : ι → ℤ) (hx : Finset.univ.gcd x = 1)
    (v : HeightOneSpectrum (𝓞 F)) :
    (∀ i j, v.valuation F (x i : F) = v.valuation F (x j : F)) ↔
      ∀ i, (x i : 𝓞 F) ∉ v.asIdeal := by
  classical
  let P := v.asIdeal.comap (Int.castRingHom (𝓞 F))
  have hunit : ∃ i, x i ∉ P := by
    by_contra! h
    have hd : Submodule.IsPrincipal.generator P ∣ Finset.univ.gcd x :=
      Finset.dvd_gcd_iff.mpr fun i _ ↦ (Submodule.IsPrincipal.mem_iff_generator_dvd P).mp (h i)
    rw [hx] at hd
    have hone : (1 : ℤ) ∈ P := (Submodule.IsPrincipal.mem_iff_generator_dvd P).mpr hd
    exact v.isPrime.one_notMem (by simpa [P] using hone)
  have heq (i : ι) : v.valuation F (x i : F) = 1 ↔ (x i : 𝓞 F) ∉ v.asIdeal := by
    rw [← v.valuation_lt_one_iff_mem (K := F)]
    change _ ↔ ¬v.valuation F (x i : F) < 1
    exact ⟨fun h ↦ not_lt.mpr h.ge,
      fun h ↦ le_antisymm (v.valuation_le_one (x i : 𝓞 F)) (le_of_not_gt h)⟩
  obtain ⟨j, hj⟩ := hunit
  exact ⟨fun hc i ↦ (heq i).mp ((hc i j).trans ((heq j).mpr hj)),
    fun h i j ↦ ((heq i).mpr (h i)).trans ((heq j).mpr (h j)).symm⟩

/-- Changing the number field by a rational algebra equivalence preserves the radical of a
primitive integer tuple, including when that field is the bottom field of definition. -/
public theorem radical_intCast_congr (e : F ≃ₐ[ℚ] E) (x : ι → ℤ)
    (hgcd : Finset.univ.gcd x = 1) :
    Vojta.Unbounded.radical (fun i ↦ (x i : F)) =
      Vojta.Unbounded.radical (fun i ↦ (x i : E)) := by
  classical
  let r := RingOfIntegers.mapRingEquiv e.toRingEquiv
  let t := HeightOneSpectrum.equivOfRingEquiv r
  unfold Vojta.Unbounded.radical
  rw [← finsum_comp_equiv t]
  apply finsum_congr
  intro v
  have hideal : (t v).asIdeal = v.asIdeal.map r := by
    change v.asIdeal.comap r.symm = _
    exact Ideal.comap_symm r
  have hmem (i : ι) : (x i : 𝓞 E) ∈ (t v).asIdeal ↔ (x i : 𝓞 F) ∈ v.asIdeal := by
    change r.symm (x i : 𝓞 E) ∈ v.asIdeal ↔ _
    rw [map_intCast]
  have hnorm : v.asIdeal.absNorm = (t v).asIdeal.absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ r hideal).toEquiv
  simp only [valuations_constant_iff x hgcd, hmem, hnorm, e.toLinearEquiv.finrank_eq]

end AbcDConjecture.Threshold
