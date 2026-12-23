/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Option
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! # Affine charts of the reference hyperplane

On each standard projective chart the eliminated coordinate gives a monic linear
relation up to sign. Its principal ideal is the reduced ideal of the reference
hyperplane, giving an effective Cartier divisor.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped nonZeroDivisors

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

variable (R : Type) [CommRing R] (n : ℕ)

local notation "A" => homogeneousSubmodule (Fin n) R
local notation "P" => Proj A

/-- The standard affine chart at `yᵢ` in the polynomial projective scheme. -/
@[expose] public def referenceChart (i : Fin n) : (P).affineOpens :=
  ⟨Proj.basicOpen A (X i), Proj.isAffineOpen_basicOpen A _ (isHomogeneous_X R i) Nat.one_pos⟩

/-- The underlying open of the `i`-th standard chart is the nonvanishing locus of `yᵢ`. -/
@[simp] public theorem referenceChart_val (i : Fin n) :
    (referenceChart R n i).1 = Proj.basicOpen A (X i) := rfl

/-- The standard affine charts cover the polynomial projective scheme. -/
public theorem exists_mem_referenceChart (x : P) : ∃ i, x ∈ (referenceChart R n i).1 := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  change x ∈ ⨆ i : Fin n, Proj.basicOpen A (X i)
  rw [Proj.iSup_basicOpen_eq_top A X ProjCoefficientChange.irrelevant_le_span_X]
  trivial

/-- The fraction `f / yᵢ` for a homogeneous linear form `f`. -/
@[expose] public def chartLinearFraction (i : Fin n) (f : A 1) : Away A (X i) :=
  HomogeneousLocalization.mk ⟨1, f, ⟨X i, isHomogeneous_X R i⟩, Submonoid.mem_powers _⟩

/-- Dehomogenization of a linear form on the standard affine chart. -/
@[expose] public def chartLinearSection (i : Fin n) : A 1 →+ Γ(P, referenceChart R n i) where
  toFun f := Proj.awayToSection A (X i) (chartLinearFraction R n i f)
  map_zero' := by
    rw [show chartLinearFraction R n i 0 = 0 by
      apply val_injective
      rw [chartLinearFraction, val_mk, Localization.mk_eq_mk', val_zero]
      exact IsLocalization.mk'_zero _, map_zero]
    rfl
  map_add' f g := by
    have h : chartLinearFraction R n i (f + g) =
        chartLinearFraction R n i f + chartLinearFraction R n i g := by
      apply val_injective
      simp only [val_add, chartLinearFraction, val_mk]
      exact (Localization.mkAddMonoidHom (⟨X i, Submonoid.mem_powers _⟩ :
        Submonoid.powers (X i : MvPolynomial (Fin n) R))).map_add f.val g.val
    rw [h, map_add]
    rfl

/-- On a chart, a linear form divided by the chart coordinate is invertible exactly
where the form does not vanish. -/
public theorem isUnit_germ_chartLinearSection (i : Fin n) (f : A 1)
    (x : P) (hx : x ∈ (referenceChart R n i).1) :
    IsUnit ((P).presheaf.germ _ x hx (chartLinearSection R n i f)) ↔
      x ∈ Proj.basicOpen A f.val := by
  let p : ProjectiveSpectrum A := x
  let : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  let e : ((P).presheaf.stalk x) ≃+* AtPrime A p.asHomogeneousIdeal.toIdeal := Proj.stalkIso' A p
  have h : (e ((P).presheaf.germ _ x hx (chartLinearSection R n i f))).val =
      IsLocalization.mk' _ f.val (⟨X i, hx⟩ : p.asHomogeneousIdeal.toIdeal.primeCompl) := by
    refine (congrArg val (Proj.stalkIso'_germ A _ p hx _)).trans ?_
    refine (ProjectiveSpectrum.Proj.awayToSection_apply A (X i)
      (chartLinearFraction R n i f) ⟨p, hx⟩).trans ?_
    rw [chartLinearFraction, val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    rfl
  rw [← isUnit_map_iff e, ← isUnit_iff_isUnit_val, h, IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

/-- The eliminated coordinate `x₀ = -∑ yⱼ` as a degree-one form. -/
@[expose] public def referenceForm : A 1 :=
  ⟨zeroSumCoord R n 0, by
    change -(∑ j : Fin n, X j) ∈ A 1
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ isHomogeneous_X R j)⟩

/-- The Cartier equation `x₀/yᵢ` on the `i`-th affine chart. -/
@[expose] public def referenceEquation (i : Fin n) : Γ(P, referenceChart R n i) :=
  chartLinearSection R n i (referenceForm R n)

/-- The standard chart ring is polynomial in the ratios `yⱼ/yᵢ` for `j ≠ i`. -/
public theorem exists_chartEquiv (i : Fin n) :
    ∃ e : MvPolynomial {j : Fin n // j ≠ i} R ≃+* Γ(P, referenceChart R n i),
      ∀ j : {j : Fin n // j ≠ i},
        e (X j) = chartLinearSection R n i ⟨X j.val, isHomogeneous_X R j.val⟩ := by
  obtain ⟨e, _, hX⟩ := projective_chart R (Fin n) i
  let E := Proj.basicOpenIsoAway A (X i) (isHomogeneous_X R i) Nat.one_pos
  exact ⟨e.trans E.commRingCatIsoToRingEquiv, fun j ↦
    congrArg (fun z ↦ Proj.awayToSection A (X i) z) (hX j)⟩

/-- The chart coordinate `yᵢ` dehomogenizes to `1` on its own chart. -/
public theorem chartLinearSection_self (i : Fin n) :
    chartLinearSection R n i ⟨X i, isHomogeneous_X R i⟩ = 1 := by
  change Proj.awayToSection A (X i) (chartLinearFraction R n i _) = 1
  rw [show chartLinearFraction R n i ⟨X i, isHomogeneous_X R i⟩ = 1 by
    apply val_injective
    rw [chartLinearFraction, val_mk, Localization.mk_eq_mk', val_one]
    exact IsLocalization.mk'_self _ _, map_one]

/-- In the polynomial coordinates of the `i`-th chart, the reference equation is
`-(1 + ∑ j, X j)`. -/
public theorem referenceEquation_polynomial (i : Fin n)
    (e : MvPolynomial {j : Fin n // j ≠ i} R ≃+* Γ(P, referenceChart R n i))
    (he : ∀ j : {j : Fin n // j ≠ i},
      e (X j) = chartLinearSection R n i ⟨X j.val, isHomogeneous_X R j.val⟩) :
    e (-(1 + ∑ j : {j : Fin n // j ≠ i}, X j)) = referenceEquation R n i := by
  let y (j : Fin n) : A 1 := ⟨X j, isHomogeneous_X R j⟩
  have hform : referenceForm R n = -(∑ j, y j) := by
    apply Subtype.ext
    change -(∑ j : Fin n, X j) = (A 1).subtype (-(∑ j, y j))
    rw [map_neg, map_sum]
    rfl
  rw [referenceEquation, hform, Fintype.sum_eq_add_sum_subtype_ne y i]
  simp only [map_neg, map_add, map_one, map_sum, he, y, chartLinearSection_self]

private theorem polynomial_linear_elimination {J : Type} [Fintype J] (h : J) :
    let f : MvPolynomial J R := -(1 + ∑ j : J, X j)
    ∃ e : MvPolynomial J R ≃+* Polynomial (MvPolynomial {j : J // j ≠ h} R),
      ∃ c : MvPolynomial {j : J // j ≠ h} R, e f = -(Polynomial.X - Polynomial.C c) := by
  classical
  let a := (Equiv.optionSubtypeNe h).symm
  let e := (renameEquiv R a).trans (optionEquivLeft R {j : J // j ≠ h})
  refine ⟨e.toRingEquiv, -(1 + ∑ j : {j : J // j ≠ h}, X j), ?_⟩
  change e (-(1 + ∑ j : J, X j)) = _
  simp only [map_neg, map_add, map_one, map_sum]
  congr 1
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ e (X j)) h]
  have hh : e (X h) = Polynomial.X := by simp [e, a]
  have hj (j : {j : J // j ≠ h}) : e (X j.val) = Polynomial.C (X j) := by
    simp [e, a, Equiv.optionSubtypeNe_symm_of_ne j.property]
  simp only [hh, hj, sub_neg_eq_add]
  ac_rfl

/-- In the chart ring the hyperplane equation is, up to sign, a monic linear
polynomial in any one of the remaining affine coordinates. -/
public theorem referenceEquation_elimination (hn : 2 ≤ n) (i : Fin n) :
    ∃ (h : {j : Fin n // j ≠ i})
      (e : Γ(P, referenceChart R n i) ≃+*
        Polynomial (MvPolynomial {j : {j : Fin n // j ≠ i} // j ≠ h} R))
      (c : MvPolynomial {j : {j : Fin n // j ≠ i} // j ≠ h} R),
      e (referenceEquation R n i) = -(Polynomial.X - Polynomial.C c) := by
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  let h : {j : Fin n // j ≠ i} := ⟨j, hj⟩
  obtain ⟨e, he⟩ := exists_chartEquiv R n i
  obtain ⟨E, c, hc⟩ := polynomial_linear_elimination R h
  refine ⟨h, e.symm.trans E, c, ?_⟩
  rw [← referenceEquation_polynomial R n i e he]
  simpa only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] using hc

variable (k : Type) [Field k]

/-- The equation cuts out a prime ideal in each standard affine chart. -/
public theorem referenceEquation_isPrime (hn : 2 ≤ n) (i : Fin n) :
    (Ideal.span {referenceEquation k n i}).IsPrime := by
  obtain ⟨h, e, c, hc⟩ := referenceEquation_elimination k n hn i
  let q := Polynomial.X - Polynomial.C c
  let I := Ideal.span {q}
  have : IsDomain (_ ⧸ I) :=
    Function.Injective.isDomain (Polynomial.quotientSpanXSubCAlgEquiv c)
      (Polynomial.quotientSpanXSubCAlgEquiv c).injective
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp ‹IsDomain (_ ⧸ I)›
  have hp := Ideal.map_isPrime_of_equiv e.symm (I := I)
  rwa [show I = Ideal.span {-q} by rw [Ideal.span_singleton_neg], Ideal.map_span,
    Set.image_singleton, ← hc, e.symm_apply_apply] at hp

/-- The vanishing ideal defining the reference divisor is already generated by
`x₀/yᵢ` on the `i`-th standard affine chart. -/
public theorem referenceDivisor_ideal_chart (hn : 2 ≤ n) (i : Fin n) :
    (referenceDivisor k n).ideal (referenceChart k n i) =
      Ideal.span {referenceEquation k n i} := by
  let S := Proj (homogeneousSubmodule (Fin n) k)
  let U : S.affineOpens := referenceChart k n i
  let hU : IsAffineOpen U.val := U.property
  let a : Γ(S, U.val) := referenceEquation k n i
  let Z : Set S := ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) k)
    {zeroSumCoord k n 0}
  change (Scheme.IdealSheafData.vanishingIdeal _).ideal U = Ideal.span {a}
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have h : hU.fromSpec ⁻¹' Z = hU.fromSpec ⁻¹' S.zeroLocus {a} := by
    ext p
    let x : S := hU.fromSpec p
    have hx : x ∈ U.val := by
      change x ∈ (U.val : Set S)
      rw [← hU.range_fromSpec]
      exact Set.mem_range_self p
    change x ∈ Z ↔ x ∈ S.zeroLocus {a}
    rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff]
    change x ∈ Z ↔ ¬ x ∈ S.basicOpen a
    rw [Scheme.mem_basicOpen _ _ _ hx]
    change x ∈ Z ↔ ¬ IsUnit (S.presheaf.germ _ x hx
      (chartLinearSection k n i (referenceForm k n)))
    rw [isUnit_germ_chartLinearSection]
    let y : ProjectiveSpectrum (homogeneousSubmodule (Fin n) k) := x
    change y ∈ ProjectiveSpectrum.zeroLocus _ {zeroSumCoord k n 0} ↔
      ¬ (zeroSumCoord k n 0 ∉ y.asHomogeneousIdeal.toIdeal)
    rw [ProjectiveSpectrum.mem_zeroLocus, Set.singleton_subset_iff, not_not]
    rfl
  calc
    _ = PrimeSpectrum.vanishingIdeal (PrimeSpectrum.zeroLocus {a}) :=
      congrArg (fun s : Set (PrimeSpectrum Γ(S, U.val)) ↦ PrimeSpectrum.vanishingIdeal s)
        (h.trans (hU.fromSpec_preimage_zeroLocus {a}))
    _ = Ideal.span {a} := by
      rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
      exact Ideal.IsPrime.radical (referenceEquation_isPrime (n := n) k hn i)

/-- The reference divisor is effective Cartier on the polynomial projective scheme. -/
public theorem reference_effectiveCartier (hn : 2 ≤ n) :
    Vojta.IsEffectiveCartier (referenceDivisor k n) := by
  intro x
  obtain ⟨i, hi⟩ := exists_mem_referenceChart k n x
  obtain ⟨h, e, c, hc⟩ := referenceEquation_elimination k n hn i
  let : IsDomain Γ(Proj (homogeneousSubmodule (Fin n) k), referenceChart k n i) :=
    Function.Injective.isDomain e e.injective
  refine ⟨referenceChart k n i, hi, referenceEquation k n i, ?_,
    referenceDivisor_ideal_chart (n := n) k hn i⟩
  refine mem_nonZeroDivisors_iff_ne_zero.mpr fun hz ↦ ?_
  have hh : -(Polynomial.X - Polynomial.C c) = 0 := hc.symm.trans (by rw [hz, map_zero])
  exact Polynomial.X_ne_C c (sub_eq_zero.mp (neg_eq_zero.mp hh))

end

end AbcDConjecture.Threshold
