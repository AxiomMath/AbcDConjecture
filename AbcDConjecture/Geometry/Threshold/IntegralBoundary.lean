/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
import AbcDConjecture.Geometry.Coordinate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.SuccPred
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # Density of the generic coordinate boundary in the integral boundary -/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra
open ProjCoefficientChange

section Substitution

variable {ι : Type} [DecidableEq ι] {S : Type} [CommRing S]

private noncomputable def specialize (h : ι) (a : MvPolynomial ι S) (ha : a.IsHomogeneous 1) :
    homogeneousSubmodule ι S →+*ᵍ homogeneousSubmodule ι S where
  toRingHom := eval₂Hom C (fun i ↦ if i = h then a else X i)
  map_mem {d f} hf := by
    refine (mem_homogeneousSubmodule _ _).mpr ?_
    have hg (i : ι) : (if i = h then a else X i).IsHomogeneous 1 := by
      split <;> first | exact ha | exact isHomogeneous_X S i
    simpa only [coe_eval₂Hom, one_mul] using
      ((mem_homogeneousSubmodule d f).mp hf).eval₂ C _ (isHomogeneous_C _) hg

private theorem specialize_X (h : ι) {a : MvPolynomial ι S} (ha : a.IsHomogeneous 1) (i : ι) :
    specialize h a ha (X i) = if i = h then a else X i := eval₂_X _ _ _

private noncomputable def substitutionPoint [IsDomain S] {h i : ι} (hi : i ≠ h)
    {a : MvPolynomial ι S} (ha : a.IsHomogeneous 1) :
    ProjectiveSpectrum (homogeneousSubmodule ι S) where
  asHomogeneousIdeal := (⊥ : HomogeneousIdeal _).comap (specialize h a ha)
  isPrime := by
    change (Ideal.comap (specialize h a ha).toRingHom (⊥ : Ideal _)).IsPrime
    infer_instance
  not_irrelevant_le := by
    intro H
    have hm := H (HomogeneousIdeal.mem_irrelevant_of_mem (homogeneousSubmodule ι S)
      Nat.one_pos (isHomogeneous_X S i))
    change specialize h a ha (X i) ∈ (⊥ : Ideal _) at hm
    exact (X_ne_zero i : (X i : MvPolynomial ι S) ≠ 0)
      (by simpa [specialize_X, hi] using Ideal.mem_bot.mp hm)

private theorem map_specialize {K : Type} [CommRing K] (φ : S →+* K) (h : ι)
    {a : MvPolynomial ι S} (ha : a.IsHomogeneous 1) (f : MvPolynomial ι S) :
    map φ (specialize h a ha f) = specialize h _ (ha.map φ) (map φ f) := by
  suffices e : (map φ).comp (specialize h a ha).toRingHom =
      (specialize h _ (ha.map φ)).toRingHom.comp (map φ) from DFunLike.congr_fun e f
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C]
    change map φ (eval₂ C _ (C r)) = eval₂ C _ (C (φ r))
    simp only [eval₂_C, MvPolynomial.map_C]
  · intro i
    simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom, MvPolynomial.map_X, specialize_X]
    split <;> simp [*]

private theorem specialize_mod {h : ι} {a : MvPolynomial ι S} (ha : a.IsHomogeneous 1)
    (p : Ideal (MvPolynomial ι S)) (hp : Ideal.Quotient.mk p (X h) = Ideal.Quotient.mk p a)
    (f : MvPolynomial ι S) :
    Ideal.Quotient.mk p (specialize h a ha f) = Ideal.Quotient.mk p f := by
  suffices e : (Ideal.Quotient.mk p).comp (specialize h a ha).toRingHom = Ideal.Quotient.mk p
    from DFunLike.congr_fun e f
  apply MvPolynomial.ringHom_ext
  · intro r
    change Ideal.Quotient.mk p (eval₂ C _ (C r)) = _
    rw [eval₂_C]
  · intro i
    simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom, specialize_X]
    split_ifs with e
    · exact e ▸ hp.symm
    · rfl

private theorem specialize_specializes {K : Type} [CommRing K] [IsDomain K] (φ : S →+* K)
    (hφ : Function.Injective φ) {h i : ι} (hi : i ≠ h) {a : MvPolynomial ι S}
    (ha : a.IsHomogeneous 1) (p : ProjectiveSpectrum (homogeneousSubmodule ι S))
    (hp : Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal (X h) =
      Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal a) :
    ProjectiveSpectrum.comapFun (gradedMap φ) (irrelevant_le_map φ)
      (substitutionPoint hi (ha.map φ)) ≤ p := by
  intro f hf
  change specialize h _ (ha.map φ) (map φ f) ∈ (⊥ : Ideal _) at hf
  have he : specialize h a ha f = 0 := (MvPolynomial.map_injective φ hφ)
    ((map_specialize φ h ha f).trans ((Ideal.mem_bot.mp hf).trans (map_zero _).symm))
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((specialize_mod ha _ hp f).symm.trans (by rw [he, map_zero]))

end Substitution

private theorem map_zeroSumCoord {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)
    (n : ℕ) (j : Fin (n + 1)) : map φ (zeroSumCoord R n j) = zeroSumCoord K n j := by
  refine Fin.cases ?_ (fun i ↦ MvPolynomial.map_X φ i) j
  simp [zeroSumCoord]

private theorem mem_boundary_iff {S : Type} [CommRing S] {n : ℕ}
    (p : ProjectiveSpectrum (homogeneousSubmodule (Fin n) S)) :
    p ∈ coordinateBoundary S n ↔ ∃ j, zeroSumCoord S n j ∈ p.asHomogeneousIdeal.toIdeal := by
  change p ∈ ProjectiveSpectrum.zeroLocus _ {_} ↔ _
  rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change (∏ j, zeroSumCoord S n j) ∈ p.asHomogeneousIdeal.toIdeal ↔ _
  simpa only [Finset.mem_univ, true_and] using
    (p.isPrime.prod_mem_iff (s := Finset.univ) (x := zeroSumCoord S n))

private theorem component_substitution {R : Type} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (p : ProjectiveSpectrum (homogeneousSubmodule (Fin n) R)) (j : Fin (n + 1))
    (hj : zeroSumCoord R n j ∈ p.asHomogeneousIdeal.toIdeal) :
    ∃ (h i : Fin n) (_ : i ≠ h) (a : MvPolynomial (Fin n) R) (ha : a.IsHomogeneous 1),
      Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal (X h) =
        Ideal.Quotient.mk p.asHomogeneousIdeal.toIdeal a ∧
        specialize h a ha (zeroSumCoord R n j) = 0 := by
  classical
  let P := p.asHomogeneousIdeal.toIdeal
  let h₀ : Fin n := ⟨0, by omega⟩
  let h₁ : Fin n := ⟨1, by omega⟩
  have hh : h₀ ≠ h₁ := by intro e; have := congrArg Fin.val e; contradiction
  induction j using Fin.cases with
  | zero =>
    let a : MvPolynomial (Fin n) R := -(∑ k : {i : Fin n // i ≠ h₀}, X k.val)
    have ha : a.IsHomogeneous 1 :=
      (IsHomogeneous.sum _ _ _ fun _ _ ↦ isHomogeneous_X R _).neg
    refine ⟨h₀, h₁, hh.symm, a, ha, ?_, ?_⟩
    · have e := Ideal.Quotient.eq_zero_iff_mem.mpr hj
      change Ideal.Quotient.mk P (-(∑ k, X k)) = 0 at e
      rw [map_neg, neg_eq_zero, Fintype.sum_eq_add_sum_subtype_ne _ h₀, map_add] at e
      simpa only [a, map_neg] using eq_neg_of_add_eq_zero_left e
    · change specialize h₀ a ha (-(∑ k, X k)) = 0
      rw [map_neg, neg_eq_zero, Fintype.sum_eq_add_sum_subtype_ne _ h₀, map_add, map_sum,
        specialize_X, ite_eq_left rfl]
      have hk (k : {i : Fin n // i ≠ h₀}) : specialize h₀ a ha (X k.val) = X k.val := by
        rw [specialize_X, ite_eq_right k.property]
      simp only [hk, a, neg_add_cancel]
  | succ h =>
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ h := by
      by_cases e : h₀ = h
      · exact ⟨h₁, e ▸ hh.symm⟩
      · exact ⟨h₀, e⟩
    refine ⟨h, i, hi, 0, isHomogeneous_zero _ _ _, ?_, ?_⟩
    · rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hj
    · change specialize h 0 _ (X h) = 0
      rw [specialize_X, ite_eq_left rfl]

/-- Contracting primes along an injective coefficient map has dense image on the boundary. -/
public theorem integral_boundary
    {R K : Type} [CommRing R] [IsDomain R] [CommRing K] [IsDomain K]
    (φ : R →+* K) (hφ : Function.Injective φ) (n : ℕ) (hn : 2 ≤ n) :
    closure (Proj.map (gradedMap φ) (irrelevant_le_map φ) '' coordinateBoundary K n) =
      coordinateBoundary R n := by
  classical
  let q := Proj.map (gradedMap (ι := Fin n) φ) (irrelevant_le_map φ)
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (ProjectiveSpectrum.isClosed_zeroLocus _ _)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj⟩ := (mem_boundary_iff z).mp hz
    refine (mem_boundary_iff _).mpr ⟨j, ?_⟩
    change map φ (zeroSumCoord R n j) ∈ z.asHomogeneousIdeal.toIdeal
    rwa [map_zeroSumCoord]
  · intro p hp
    change ProjectiveSpectrum (homogeneousSubmodule (Fin n) R) at p
    obtain ⟨j, hj⟩ := (mem_boundary_iff p).mp hp
    obtain ⟨h, i, hi, a, ha, hq, hz⟩ := component_substitution hn p j hj
    let z := substitutionPoint hi (ha.map φ)
    have hzb : z ∈ coordinateBoundary K n := by
      refine (mem_boundary_iff z).mpr ⟨j, ?_⟩
      change specialize h _ (ha.map φ) (zeroSumCoord K n j) ∈ (⊥ : Ideal _)
      rw [Ideal.mem_bot, ← map_zeroSumCoord φ, ← map_specialize φ h ha, hz, map_zero]
    refine closure_mono (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem q hzb)) ?_
    exact (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp
      (specialize_specializes φ hφ hi ha p hq)

end AbcDConjecture.Threshold
