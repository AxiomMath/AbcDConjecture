/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.FinCases

/-! # The three marked projective-line parameters -/

open AlgebraicGeometry MvPolynomial

namespace AbcDConjecture.Threshold.BinaryCurve

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

section LineCharts

open HomogeneousLocalization

variable (K : Type) [Field K]

local notation "B" => homogeneousSubmodule (Fin 2) K

/-- On the `X i ≠ 0` chart of the projective line, the coordinate is `X j / X i`. -/
public theorem line_chart (i j : Fin 2) (h : j ≠ i) :
    ∃ e : Polynomial K ≃+* Away B (X i),
      (∀ c, e (Polynomial.C c) = fromZeroRingHom B _ (algebraMap K (B 0) c)) ∧
      e Polynomial.X = HomogeneousLocalization.mk ⟨1, ⟨X j, isHomogeneous_X K j⟩,
        ⟨X i, isHomogeneous_X K i⟩, Submonoid.mem_powers _⟩ := by
  let : Unique {q : Fin 2 // q ≠ i} :=
    { default := ⟨j, h⟩
      uniq := by
        rintro ⟨q, hq⟩
        change q ≠ i at hq
        apply Subtype.ext
        change q = j
        by_contra hqj
        have hu : ({i, j, q} : Finset (Fin 2)).card ≤ 2 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
        simp [Ne.symm h, Ne.symm hq, Ne.symm hqj] at hu }
  obtain ⟨e, hC, hX⟩ := projective_chart K (Fin 2) i
  let E := MvPolynomial.uniqueAlgEquiv K {q : Fin 2 // q ≠ i}
  refine ⟨E.symm.toRingEquiv.trans e, ?_, ?_⟩
  · intro c
    have he : E.symm (Polynomial.C c) = C c := by
      apply E.injective
      simp [E]
    exact (congrArg e he).trans (hC c)
  · have he : E.symm Polynomial.X = X ⟨j, h⟩ := by
      apply E.injective
      simp [E]
    exact (congrArg e he).trans (hX ⟨j, h⟩)

/-- The equation `X j - c * X i = 0` cuts out a closed singleton on the projective line. -/
public theorem line_mark (i j : Fin 2) (h : j ≠ i) (c : K) :
    ∃ p : Proj B, IsClosed ({p} : Set (Proj B)) ∧
      ProjectiveSpectrum.zeroLocus B {X j - C c * X i} = ({p} : Set (Proj B)) := by
  classical
  let f : MvPolynomial (Fin 2) K := X j - C c * X i
  have hf : f ∈ B 1 := by
    apply (isHomogeneous_X K j).sub
    exact (isHomogeneous_X K i).C_mul c
  let U := Proj.basicOpen B (X i)
  have hsub : ProjectiveSpectrum.zeroLocus B {f} ⊆ (U : Set (Proj B)) := by
    intro p hp
    change ProjectiveSpectrum B at p
    change X i ∉ p.asHomogeneousIdeal.toIdeal
    intro hi
    have hm : f ∈ p.asHomogeneousIdeal.toIdeal := Set.singleton_subset_iff.mp hp
    have hj : X j ∈ p.asHomogeneousIdeal.toIdeal := by
      simpa [f] using p.asHomogeneousIdeal.toIdeal.add_mem hm (Ideal.mul_mem_left _ (C c) hi)
    exact p.not_irrelevant_le (ProjCoefficientChange.irrelevant_le_span_X.trans
      (Ideal.span_le.mpr (by
        rintro _ ⟨x, rfl⟩
        fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all)))
  let ι := Proj.awayι B (X i) (isHomogeneous_X K i) Nat.one_pos
  let : IsOpenImmersion ι :=
    Proj.instIsOpenImmersionAwayι B (X i) (isHomogeneous_X K i) Nat.one_pos
  have he := Proj.awayι_preimage_basicOpen B (isHomogeneous_X K i) Nat.one_pos hf Nat.one_pos
  obtain ⟨e, hC, hX⟩ := line_chart K i j h
  have hr : Away.isLocalizationElem (isHomogeneous_X K i) hf =
      e (Polynomial.X - Polynomial.C c) := by
    rw [map_sub, hX, hC]
    apply val_injective
    let S := Localization.Away (X i : MvPolynomial (Fin 2) K)
    let d : Submonoid.powers (X i : MvPolynomial (Fin 2) K) := ⟨X i, Submonoid.mem_powers _⟩
    rw [val_sub]
    change Localization.mk (f ^ 1) (⟨X i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X i)) =
      Localization.mk (X j) d - algebraMap (MvPolynomial (Fin 2) K) S (C c)
    simp only [pow_one, Localization.mk_eq_mk']
    symm
    apply (IsLocalization.eq_mk'_iff_mul_eq).mpr
    rw [sub_mul, IsLocalization.mk'_spec, ← map_mul, ← map_sub]
  let T := (Polynomial.evalRingHom c).comp e.symm.toRingHom
  have hsur : Function.Surjective T := by
    intro r
    exact ⟨e (Polynomial.C r), by simp [T]⟩
  have hker : RingHom.ker T = Ideal.span {e (Polynomial.X - Polynomial.C c)} := by
    change Ideal.comap e.symm.toRingHom (RingHom.ker (Polynomial.evalRingHom c)) = _
    refine (Ideal.comap_symm e).trans ?_
    rw [Polynomial.ker_evalRingHom, Ideal.map_span, Set.image_singleton]
  let m : PrimeSpectrum (Away B (X i)) := ⟨RingHom.ker T, RingHom.ker_isPrime T⟩
  have hmmax : m.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective T hsur
  have hm (z : PrimeSpectrum (Away B (X i))) :
      ι z ∈ ProjectiveSpectrum.zeroLocus B {f} ↔ z = m := by
    have hbasic : ι z ∈ Proj.basicOpen B f ↔ Away.isLocalizationElem (isHomogeneous_X K i) hf
        ∉ z.asIdeal := by
      change z ∈ ι ⁻¹ᵁ Proj.basicOpen B f ↔ _
      rw [he]
      rfl
    have hl : ι z ∈ ProjectiveSpectrum.zeroLocus B {f} ↔ ι z ∉ Proj.basicOpen B f := by
      change (ι z : ProjectiveSpectrum B) ∈ ProjectiveSpectrum.zeroLocus B {f} ↔
        (ι z : ProjectiveSpectrum B) ∉
          (ProjectiveSpectrum.basicOpen B f : Set (ProjectiveSpectrum B))
      rw [ProjectiveSpectrum.basicOpen_eq_zeroLocus_compl]
      exact not_not.symm
    rw [hl, hbasic, not_not, hr, ← Ideal.span_singleton_le_iff_mem, ← hker]
    exact ⟨fun hle => PrimeSpectrum.ext (hmmax.eq_of_le (show z.asIdeal ≠ ⊤ from z.isPrime.ne_top)
      hle).symm, fun hz => hz ▸ le_rfl⟩
  have hEq : ProjectiveSpectrum.zeroLocus B {f} = ({ι m} : Set (Proj B)) := by
    ext x
    constructor
    · intro hx
      have hu : x ∈ ι.opensRange := by
        rw [show ι.opensRange = U from Proj.opensRange_awayι B _ _ Nat.one_pos]
        exact hsub hx
      obtain ⟨z, rfl⟩ := hu
      exact Set.mem_singleton_iff.mpr (congrArg ι ((hm z).mp hx))
    · intro hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact (hm m).mpr rfl
  exact ⟨ι m, hEq ▸ ProjectiveSpectrum.isClosed_zeroLocus B {f}, hEq⟩

/-- The zero loci of `X 0`, `X 1`, and `X 0 + X 1` give three distinct closed points. -/
public theorem line_marks : ∃ D : Finset (Proj B), D.card = 3 ∧
    (∀ x ∈ D, IsClosed ({x} : Set (Proj B))) ∧
    (D : Set (Proj B)) = ProjectiveSpectrum.zeroLocus B {X 0} ∪
      ProjectiveSpectrum.zeroLocus B {X 1} ∪ ProjectiveSpectrum.zeroLocus B {X 0 + X 1} := by
  classical
  obtain ⟨p, hp, he₀⟩ := line_mark K 1 0 (by decide) 0
  obtain ⟨q, hq, he₁⟩ := line_mark K 0 1 (by decide) 0
  obtain ⟨r, hr, he₂⟩ := line_mark K 1 0 (by decide) (-1)
  simp only [map_zero, zero_mul, sub_zero] at he₀ he₁
  simp only [map_neg, map_one, neg_one_mul, sub_neg_eq_add] at he₂
  have hab (x : Proj B) : ¬ (X 0 ∈ (x : ProjectiveSpectrum B).asHomogeneousIdeal.toIdeal ∧
      X 1 ∈ (x : ProjectiveSpectrum B).asHomogeneousIdeal.toIdeal) := by
    rintro ⟨h₀, h₁⟩
    exact (x : ProjectiveSpectrum B).not_irrelevant_le
      (ProjCoefficientChange.irrelevant_le_span_X.trans
        (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)))
  have h₀ : X 0 ∈ (p : ProjectiveSpectrum B).asHomogeneousIdeal.toIdeal := by
    have hm : p ∈ (ProjectiveSpectrum.zeroLocus B {X 0} : Set (Proj B)) := by
      rw [he₀]
      rfl
    exact Set.singleton_subset_iff.mp hm
  have h₁ : X 1 ∈ (q : ProjectiveSpectrum B).asHomogeneousIdeal.toIdeal := by
    have hm : q ∈ (ProjectiveSpectrum.zeroLocus B {X 1} : Set (Proj B)) := by
      rw [he₁]
      rfl
    exact Set.singleton_subset_iff.mp hm
  have h₂ : X 0 + X 1 ∈ (r : ProjectiveSpectrum B).asHomogeneousIdeal.toIdeal := by
    have hm : r ∈ (ProjectiveSpectrum.zeroLocus B {X 0 + X 1} : Set (Proj B)) := by
      rw [he₂]
      rfl
    exact Set.singleton_subset_iff.mp hm
  have hpq : p ≠ q := fun h => hab p ⟨h₀, h ▸ h₁⟩
  have hpr : p ≠ r := by
    rintro rfl
    apply hab p
    refine ⟨h₀, ?_⟩
    simpa using Ideal.sub_mem _ h₂ h₀
  have hqr : q ≠ r := by
    rintro rfl
    apply hab q
    exact ⟨by simpa using Ideal.sub_mem _ h₂ h₁, h₁⟩
  refine ⟨{p, q, r}, by simp [hpq, hpr, hqr], ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [he₀, he₁, he₂, Finset.coe_insert, Finset.coe_singleton, Set.insert_eq]
    exact (Set.union_assoc _ _ _).symm

end LineCharts

end

end AbcDConjecture.Threshold.BinaryCurve
