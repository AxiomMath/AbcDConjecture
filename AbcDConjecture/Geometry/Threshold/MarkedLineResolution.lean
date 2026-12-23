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
import AbcDConjecture.Geometry.Threshold.CurveNumerical
import AbcDConjecture.Geometry.Threshold.MarkedLineFunctions
import AbcDConjecture.Geometry.Threshold.MarkedLineSNC
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Geometry.Threshold.ReferenceLine
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! # The identity resolution of a finitely marked projective line -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (k : Type) [Field k]

local notation "A" => homogeneousSubmodule (Fin 2) k
local notation "ProjLine" => Proj A

private theorem reference_support_singleton :
    ∃ p : ProjLine, ((referenceDivisor k 2).support : Set ProjLine) = {p} := by
  let U := referenceChart k 2 1
  have hU : IsAffineOpen U.val := U.property
  let I := referenceDivisor k 2
  let Z : Set ProjLine := I.support
  have hZU : Z ⊆ U.val := by
    intro x hx
    have hform : -(X (0 : Fin 2) + X (1 : Fin 2)) ∈ x.asHomogeneousIdeal.toIdeal := by
      change x ∈ ((referenceDivisor k 2).support : Set ProjLine) at hx
      rw [referenceDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hx
      exact (ProjectiveSpectrum.mem_zeroLocus A x _).mp hx
        (by simp [zeroSumCoord, Fin.sum_univ_two])
    change x ∈ (referenceChart k 2 1).val
    rw [referenceChart_val]
    change X (1 : Fin 2) ∉ x.asHomogeneousIdeal.toIdeal
    intro hx1
    have hsum : X (0 : Fin 2) + X (1 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal := by
      simpa only [neg_neg] using x.asHomogeneousIdeal.toIdeal.neg_mem hform
    have hx0 : X (0 : Fin 2) ∈ x.asHomogeneousIdeal.toIdeal := by
      simpa only [add_sub_cancel_right] using x.asHomogeneousIdeal.toIdeal.sub_mem hsum hx1
    obtain ⟨j, hj⟩ := exists_mem_referenceChart k 2 x
    rw [referenceChart_val] at hj
    change X j ∉ x.asHomogeneousIdeal.toIdeal at hj
    fin_cases j
    · exact hj hx0
    · exact hj hx1
  let J := I.ideal U
  have hJ : J.IsMaximal := by
    obtain ⟨h, e, c, hc⟩ := referenceEquation_elimination k 2 (by decide) 1
    let K := MvPolynomial {j : {j : Fin 2 // j ≠ 1} // j ≠ h} k
    have : IsEmpty {j : {j : Fin 2 // j ≠ 1} // j ≠ h} := ⟨fun j => by
      obtain ⟨⟨j, hj⟩, hjh⟩ := j
      obtain ⟨h, hh⟩ := h
      apply hjh
      apply Subtype.ext
      apply Fin.ext
      change j.val = h.val
      have hj' : j.val ≠ 1 := fun he => hj (Fin.ext he)
      have hh' : h.val ≠ 1 := fun he => hh (Fin.ext he)
      have hjlt := j.isLt
      have hhlt := h.isLt
      omega⟩
    let Q : Ideal (Polynomial K) := Ideal.span {Polynomial.X - Polynomial.C c}
    let q := (Polynomial.quotientSpanXSubCAlgEquiv c).toRingEquiv.trans
      (MvPolynomial.isEmptyRingEquiv (R := k) (σ := {j : {j : Fin 2 // j ≠ 1} // j ≠ h}))
    have : Q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (q.isField (Field.toIsField k))
    have hm := Ideal.map_isMaximal_of_equiv e.symm (p := Q)
    have he : Q = Ideal.span {-(Polynomial.X - Polynomial.C c)} := by
      rw [Ideal.span_singleton_neg]
    rwa [he, Ideal.map_span, Set.image_singleton, ← hc, e.symm_apply_apply,
      ← referenceDivisor_ideal_chart (k := k) (n := 2) (by decide) 1] at hm
  let f : PrimeSpectrum Γ(ProjLine, U) → ProjLine := fun y ↦ hU.fromSpec y
  let q : PrimeSpectrum Γ(ProjLine, U) := ⟨J, hJ.isPrime⟩
  have hr : Set.range f = (U.val : Set ProjLine) := hU.range_fromSpec
  let W := (ProjLine).zeroLocus (U := U.val) (J : Set Γ(ProjLine, U))
  have hzero : f ⁻¹' W = PrimeSpectrum.zeroLocus (J : Set Γ(ProjLine, U)) :=
    hU.fromSpec_preimage_zeroLocus _
  have he : f ⁻¹' Z = {q} := by
    calc
      f ⁻¹' Z = f ⁻¹' W := by
        ext y
        have hy : f y ∈ (U.val : Set ProjLine) := hr ▸ Set.mem_range_self y
        exact Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) hy
      _ = PrimeSpectrum.zeroLocus (J : Set Γ(ProjLine, U)) := hzero
      _ = {q} := PrimeSpectrum.zeroLocus_eq_singleton J
  refine ⟨f q, ?_⟩
  change Z = {f q}
  rw [← Set.image_singleton, ← he, Set.image_preimage_eq_inter_range, hr]
  exact (Set.inter_eq_self_of_subset_left hZU).symm

/-- The reference equation `−(y₁ + y₂) = 0` cuts out the reduced point `(-1 : 1)`. -/
public theorem projectiveLine_reference_point :
    ∃ (p : ProjLine) (hp : IsClosed {p}),
      referenceDivisor k 2 = Scheme.IdealSheafData.vanishingIdeal ⟨{p}, hp⟩ := by
  obtain ⟨p, hp⟩ := reference_support_singleton k
  let I := referenceDivisor k 2
  have hclosed : IsClosed ({p} : Set ProjLine) := hp ▸ I.support.isClosed
  refine ⟨p, hclosed, ?_⟩
  unfold referenceDivisor at hp ⊢
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hp
  congr 1
  exact SetLike.coe_injective hp

/-- The identity gives a log resolution of any closed finite marking. -/
public theorem projectiveLine_identity_resolution (D : Finset ProjLine)
    (hD : ∀ x ∈ D, IsClosed {x}) :
    Vojta.Resolution (projection k 2) (D : Set ProjLine) (𝟙 ProjLine) := by
  refine ⟨polynomial_proj_isIntegral k (Fin 2), ?_, ?_, ?_, ?_⟩
  · simpa only [Category.id_comp] using projectiveLine_smooth k
  · simpa only [Category.id_comp] using model_projective k 2
  · refine ⟨ProjLine, 𝟙 ProjLine, inferInstance, inferInstance, ?_, ?_⟩ <;>
      rw [Category.id_comp] <;> infer_instance
  · change Vojta.HasSimpleNormalCrossings (.vanishingIdeal (.closure (D : Set ProjLine)))
    exact projectiveLine_marking_snc k D hD

noncomputable local instance (H : (ProjLine).Modules) (x : ProjLine) :
    Module ((ProjLine).presheaf.stalk x) (H.presheaf.stalk x : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := (ProjLine).presheaf) (M := H.val) x

/-- The section-degree theorem and the reduced marking stalks give degree one. -/
public theorem projectiveLine_degree_of_point [IsAlgClosed k]
    (p : ProjLine) (hp : IsClosed {p}) {H : (ProjLine).Modules}
    (h : Vojta.LineOf (.vanishingIdeal ⟨{p}, hp⟩) H) : Vojta.degree H = 1 := by
  classical
  let : IsIntegral ProjLine := polynomial_proj_isIntegral k (Fin 2)
  let : IsDiscreteValuationRing ((ProjLine).presheaf.stalk p) := projectiveLine_stalk_dvr k p hp
  let D : Finset ProjLine := {p}
  have hD (x : ProjLine) (hx : x ∈ D) : IsClosed {x} := by
    rwa [Finset.mem_singleton.mp hx]
  have he : Closeds.closure (D : Set ProjLine) = ⟨{p}, hp⟩ := by
    apply SetLike.coe_injective
    change closure (D : Set ProjLine) = {p}
    rw [show (D : Set ProjLine) = {p} from Finset.coe_singleton p, hp.closure_eq]
  have hm (x : ProjLine) := marking_idealAt D hD x
  simp only [he] at hm
  obtain ⟨hH, s, hs⟩ := h
  have hn : s ≠ 0 := by
    rintro rfl
    obtain ⟨e, _, h⟩ := hs p
    exact (nonZeroDivisors.ne_zero h) (by rw [map_zero, map_zero])
  have h₁ : Vojta.mult H s p = 1 := by
    obtain ⟨e, h, _⟩ := hs p
    have he' := (hm p).1 (Finset.mem_singleton_self p)
    exact mult_eq_of_span_maximalIdeal_pow s p e 1 (by rw [pow_one, ← h, he'])
  have h₀ (x : ProjLine) (hx : x ∉ D) : Vojta.mult H s x = 0 := by
    obtain ⟨e, h, _⟩ := hs x
    have htop :
        Submodule.span ((ProjLine).presheaf.stalk x) {H.presheaf.germ ⊤ x trivial s} = ⊤ := by
      rw [← Submodule.map_eq_top_iff (e := e), Submodule.map_span, Set.image_singleton]
      change Ideal.span {e (H.presheaf.germ ⊤ x trivial s)} = ⊤
      rw [← h, (hm x).2 hx]
    rw [Vojta.mult, htop]
    exact Module.length_eq_zero
  rw [projectiveLine_degree_section k H hH s hn, Vojta.zeros,
    finsum_eq_sum_of_support_subset _ (s := D) (fun x hx ↦ by
      by_contra h
      exact hx (show (Vojta.mult H s x).toNat = 0 by rw [h₀ x h]; rfl))]
  simp [D, h₁]

/-- The reference Cartier line supplies a divisor line for a reduced closed point. -/
public theorem projectiveLine_reference_witness :
    ∃ (p : ProjLine) (hp : IsClosed {p}) (H : (ProjLine).Modules),
      Vojta.LineOf (.vanishingIdeal ⟨{p}, hp⟩) H := by
  obtain ⟨p, hp, he⟩ := projectiveLine_reference_point k
  obtain ⟨H, hH⟩ := (reference_line k 2 (by decide)).2.1
  exact ⟨p, hp, H, he ▸ hH⟩

end

/-- The standard projective line with a reduced finite marking is already a log resolution.
A divisor line cutting out a single closed point has degree one, and such a line exists. -/
public theorem marked_line_resolution
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    let X := Proj (homogeneousSubmodule (Fin 2) k)
    (∀ D : Finset X, (∀ x ∈ D, IsClosed {x}) →
      Vojta.Resolution (projection k 2) (D : Set X) (𝟙 X)) ∧
      (∀ (p : X) (hp : IsClosed {p}) H,
        Vojta.LineOf (.vanishingIdeal ⟨{p}, hp⟩) H → Vojta.degree H = 1) ∧
      ∃ (p : X) (hp : IsClosed {p}) (H : X.Modules),
        Vojta.LineOf (.vanishingIdeal ⟨{p}, hp⟩) H := by
  exact ⟨projectiveLine_identity_resolution k,
    fun p hp _ ↦ projectiveLine_degree_of_point k p hp, projectiveLine_reference_witness k⟩

end AbcDConjecture.Threshold
