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
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Topology.Sets.Opens

/-! # Smoothness and simple normal crossings on the projective line -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

variable (k : Type) [Field k]

local notation "A" => homogeneousSubmodule (Fin 2) k
local notation "ProjLine" => Proj A

local instance : IsIntegral ProjLine := polynomial_proj_isIntegral k (Fin 2)

/-- The standard structure map of the projective line is smooth on its two variable charts. -/
public theorem projectiveLine_smooth : Smooth (projection k 2) := by
  let : IsZariskiLocalAtSource (@Smooth.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0})
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth.{0})
    (ProjCoefficientChange.variableCover k (Fin 2)).openCover
  intro i
  change Fin 2 at i
  have hX : X i ∈ A 1 := isHomogeneous_X k i
  change Smooth (Proj.awayι A (X i) hX Nat.one_pos ≫ projection k 2)
  rw [projection]
  rw [Proj.awayι_toSpecZero_assoc A (X i) hX Nat.one_pos, ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  obtain ⟨e, he, _⟩ := projective_chart k (Fin 2) i
  change ((HomogeneousLocalization.fromZeroRingHom A _).comp (algebraMap k (A 0))).Smooth
  have eq : (HomogeneousLocalization.fromZeroRingHom A (Submonoid.powers (X i))).comp
      (algebraMap k (A 0)) =
        e.toRingHom.comp (algebraMap k (MvPolynomial {j : Fin 2 // j ≠ i} k)) := by
    exact RingHom.ext fun r => (he r).symm
  rw [eq]
  exact (RingHom.smooth_algebraMap.mpr inferInstance).comp (RingHom.Smooth.of_bijective e.bijective)

private theorem lineChart_polynomial (i : Fin 2) :
    Nonempty (Γ(ProjLine, referenceChart k 2 i) ≃+* Polynomial k) := by
  let : Unique {j : Fin 2 // j ≠ i} :=
    { default := ⟨i.rev, by
        have h := i.isLt
        simp only [Fin.ne_iff_vne, Fin.val_rev]
        omega⟩
      uniq j := by
        have h := i.isLt
        have hj := j.val.isLt
        have hn : j.val.val ≠ i.val := fun h => j.property (Fin.ext h)
        apply Subtype.ext
        apply Fin.ext
        simp only [Fin.val_rev]
        omega }
  obtain ⟨e, _, _⟩ := projective_chart k (Fin 2) i
  let E := (Proj.basicOpenIsoAway A (X i) (isHomogeneous_X k i) Nat.one_pos)
    |>.commRingCatIsoToRingEquiv
  exact ⟨E.symm.trans (e.symm.trans (MvPolynomial.uniqueAlgEquiv k _).toRingEquiv)⟩

private theorem stalk_field_or_parameter (x : ProjLine) :
    (IsField ((ProjLine).presheaf.stalk x) ∧ ¬ IsClosed {x}) ∨
      ∃ a : (ProjLine).presheaf.stalk x,
        IsLocalRing.maximalIdeal ((ProjLine).presheaf.stalk x) = Ideal.span {a} ∧
          IsDiscreteValuationRing ((ProjLine).presheaf.stalk x) := by
  obtain ⟨i, hi⟩ := exists_mem_referenceChart k 2 x
  let U := referenceChart k 2 i
  have hU : IsAffineOpen U.val := U.property
  let p := hU.primeIdealOf ⟨x, hi⟩
  let R := Γ(ProjLine, U)
  let S := (ProjLine).presheaf.stalk x
  let : Algebra R S := ((ProjLine).presheaf.germ U.val x hi).hom.toAlgebra
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime S p.asIdeal := hU.isLocalization_stalk ⟨x, hi⟩
  obtain ⟨e⟩ := lineChart_polynomial k i
  have : IsDomain R := Function.Injective.isDomain e e.injective
  have : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  have hm : p.asIdeal.map (algebraMap R S) = IsLocalRing.maximalIdeal S :=
    IsLocalization.AtPrime.map_eq_maximalIdeal _ _
  by_cases hp : p.asIdeal = ⊥
  · left
    refine ⟨IsLocalRing.isField_iff_maximalIdeal_eq.mpr (by rw [← hm, hp, Ideal.map_bot]), ?_⟩
    intro hx
    have hmax : p.asIdeal.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hi⟩ hx
    have hF : IsField R := Ring.isField_iff_maximal_bot.mpr (hp ▸ hmax)
    exact Polynomial.not_isField k (e.symm.isField hF)
  · right
    have : IsDiscreteValuationRing S :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp S
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (IsLocalRing.maximalIdeal S)
    exact ⟨a, ha, inferInstance⟩

/-- The stalk at each closed point of the projective line is a discrete valuation ring. -/
public theorem projectiveLine_stalk_dvr (x : ProjLine) (hx : IsClosed {x})
    [IsDomain ((ProjLine).presheaf.stalk x)] :
    IsDiscreteValuationRing ((ProjLine).presheaf.stalk x) := by
  rcases stalk_field_or_parameter k x with ⟨_, h⟩ | ⟨_, _, h⟩
  · exact (h hx).elim
  · exact h

/-- The projective line has stalks of dimension at most one. -/
public theorem projectiveLine_stalk_krullDimLE (x : ProjLine) :
    Ring.KrullDimLE 1 ((ProjLine).presheaf.stalk x) := by
  rw [Ring.krullDimLE_iff]
  rcases stalk_field_or_parameter k x with ⟨h, _⟩ | ⟨_, _, h⟩
  · rw [ringKrullDim_eq_zero_of_isField h]
    exact zero_le_one
  · exact (IsDiscreteValuationRing.ringKrullDim_eq_one _).le

/-- The reduced ideal of a finite set of closed points is the maximal ideal at its markings,
and is the unit ideal elsewhere. -/
public theorem marking_idealAt {Y : Scheme.{0}} (D : Finset Y) (hD : ∀ x ∈ D, IsClosed {x})
    (x : Y) :
    let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (D : Set Y))
    (x ∈ D → Vojta.idealAt I x = IsLocalRing.maximalIdeal (Y.presheaf.stalk x)) ∧
      (x ∉ D → Vojta.idealAt I x = ⊤) := by
  classical
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (D : Set Y))
  change (x ∈ D → Vojta.idealAt I x = _) ∧ (x ∉ D → Vojta.idealAt I x = ⊤)
  have closed (E : Finset Y) (hE : ∀ y ∈ E, IsClosed {y}) : IsClosed (E : Set Y) := by
    rw [show (E : Set Y) = ⋃ y ∈ E, ({y} : Set Y) by ext y; simp]
    exact E.finite_toSet.isClosed_biUnion hE
  let aff (U : Y.affineOpens) : IsAffineOpen U.val := U.property
  have hv (U : Y.affineOpens) :
      I.ideal U = PrimeSpectrum.vanishingIdeal
        ((fun y : PrimeSpectrum Γ(Y, U) ↦ (aff U).fromSpec y) ⁻¹' (D : Set Y)) := by
    dsimp only [I]
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    change PrimeSpectrum.vanishingIdeal (_ ⁻¹' closure (D : Set Y)) = _
    rw [(closed D hD).closure_eq]
    rfl
  have map_prime (U : Y.affineOpens) (hx : x ∈ U.val) :
      ((aff U).primeIdealOf ⟨x, hx⟩).asIdeal.map (Y.presheaf.germ U.val x hx).hom =
        IsLocalRing.maximalIdeal (Y.presheaf.stalk x) := by
    let := (Y.presheaf.germ U.val x hx).hom.toAlgebra
    have := (aff U).isLocalization_stalk ⟨x, hx⟩
    exact IsLocalization.AtPrime.map_eq_maximalIdeal _ _
  let W : Y.Opens := ⟨(↑(D.erase x) : Set Y)ᶜ, (closed (D.erase x)
    (fun y hy => hD y (Finset.mem_of_mem_erase hy))).isOpen_compl⟩
  have hxW : x ∈ W := by simp [W]
  obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hxW
  let V : Y.affineOpens := ⟨U, hU⟩
  let p := (aff V).primeIdealOf ⟨x, hxU⟩
  have eq_of_mem (y : PrimeSpectrum Γ(Y, V)) (hy : (aff V).fromSpec y ∈ D) :
      (aff V).fromSpec y = x := by
    have hr : (aff V).fromSpec y ∈ ((aff V).fromSpec).opensRange := ⟨y, rfl⟩
    rw [(aff V).opensRange_fromSpec] at hr
    have hmem := hUW hr
    by_contra h
    exact hmem (Finset.mem_erase.mpr ⟨h, hy⟩)
  have hj : (I.ideal V).map (Y.presheaf.germ V.val x hxU).hom ≤ Vojta.idealAt I x := by
    unfold Vojta.idealAt
    exact le_iSup_of_le V (le_iSup (fun hy : x ∈ V.val ↦
      (I.ideal V).map (Y.presheaf.germ V.val x hy).hom) hxU)
  constructor
  · intro hx
    apply le_antisymm
    · apply iSup_le fun T => iSup_le fun hxT => ?_
      rw [← map_prime T hxT, hv T, ← PrimeSpectrum.vanishingIdeal_singleton]
      apply Ideal.map_mono
      apply PrimeSpectrum.vanishingIdeal_anti_mono
      rw [Set.singleton_subset_iff]
      change (aff T).fromSpec ((aff T).primeIdealOf ⟨x, hxT⟩) ∈ D
      rwa [IsAffineOpen.fromSpec_primeIdealOf]
    · have he : (fun y : PrimeSpectrum Γ(Y, V) ↦ (aff V).fromSpec y) ⁻¹' (D : Set Y) = {p} := by
        ext y
        constructor
        · intro hy
          exact (aff V).fromSpec.isOpenEmbedding.injective
            ((eq_of_mem y hy).trans ((aff V).fromSpec_primeIdealOf ⟨x, hxU⟩).symm)
        · rintro rfl
          change (aff V).fromSpec ((aff V).primeIdealOf ⟨x, hxU⟩) ∈ D
          rwa [IsAffineOpen.fromSpec_primeIdealOf]
      rw [hv V, he, PrimeSpectrum.vanishingIdeal_singleton, map_prime V hxU] at hj
      exact hj
  · intro hx
    have he : (fun y : PrimeSpectrum Γ(Y, V) ↦ (aff V).fromSpec y) ⁻¹' (D : Set Y) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => hx ?_
      have hy' : (aff V).fromSpec y ∈ D := hy
      rwa [eq_of_mem y hy'] at hy'
    apply top_unique
    rwa [hv V, he, PrimeSpectrum.vanishingIdeal_empty, Ideal.map_top] at hj

private theorem crossing_of_field {R : Type} [CommRing R] [IsLocalRing R] (h : IsField R) :
    Vojta.Crossing (⊤ : Ideal R) := by
  refine ⟨Fin 0, inferInstance, Fin.elim0, Function.injective_of_subsingleton _, ?_, ?_,
    0, id, Function.injective_id, ?_⟩
  · rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp h]
    simp
  · simpa using ringKrullDim_eq_zero_of_isField h
  · simp

private theorem crossing_of_parameter {R : Type} [CommRing R] [IsLocalRing R] (a : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {a}) (hd : ringKrullDim R = 1)
    (I : Ideal R) (hI : I = ⊤ ∨ I = IsLocalRing.maximalIdeal R) : Vojta.Crossing I := by
  refine ⟨Fin 1, inferInstance, fun _ => a, Function.injective_of_subsingleton _, ?_, ?_, ?_⟩
  · simpa only [Set.range_const] using hm
  · simpa using hd
  · rcases hI with rfl | rfl
    · exact ⟨0, Fin.elim0, Function.injective_of_subsingleton _, by simp⟩
    · exact ⟨1, id, Function.injective_id, by simpa using hm⟩

/-- A reduced finite marking on the projective line has simple normal crossings. -/
public theorem projectiveLine_marking_snc (D : Finset ProjLine) (hD : ∀ x ∈ D, IsClosed {x}) :
    Vojta.HasSimpleNormalCrossings (.vanishingIdeal (.closure (D : Set ProjLine))) := by
  classical
  intro x
  obtain ⟨hm, hn⟩ := marking_idealAt D hD x
  rcases stalk_field_or_parameter k x with ⟨hf, hx⟩ | ⟨a, ha, hv⟩
  · rw [hn (fun h => hx (hD x h))]
    exact crossing_of_field hf
  · exact crossing_of_parameter a ha (IsDiscreteValuationRing.ringKrullDim_eq_one _) _
      (if hx : x ∈ D then Or.inr (hm hx) else Or.inl (hn hx))

end

end AbcDConjecture.Threshold
