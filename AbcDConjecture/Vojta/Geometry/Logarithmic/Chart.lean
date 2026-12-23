/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
public import AbcDConjecture.Transcendence.Geo.Smooth.RingDefs
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Topology.Sets.Closeds
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Transcendence.Geo.Ideal.Smooth
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
import AbcDConjecture.Transcendence.Geo.Smooth.RingCriterion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Sober

/-!
# Local boundary coordinate systems

Relative SNC boundaries over reduced bases admit logarithmic charts. At the generic point,
the logarithmic derivatives of their coordinates give a basis of Kähler differentials.
-/

@[expose] public section

noncomputable section

open AbcDConjecture CategoryTheory _root_.AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

namespace AbcDConjecture.Vojta.Geometry

open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry (Sp)

variable {X Y S : Scheme.{0}}
variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

namespace IsLogChart

variable {z : ι → X.presheaf.stalk x}

lemma reindex {κ : Type} [Fintype κ] (h : IsLogChart f D x z) (e : κ ≃ ι) :
    IsLogChart f D x (z ∘ e) :=
  ⟨h.chart.reindex e, (e.prod_comp z).symm ▸ h.eqn⟩

lemma regular (h : IsLogChart f D x z) (i : ι) : z i ∈ (X.presheaf.stalk x)⁰ :=
  h.chart.coord.mem_nonZeroDivisors i

lemma ne_zero (h : IsLogChart f D x z) (i : ι) : z i ≠ 0 :=
  nonZeroDivisors.ne_zero (h.regular i)

lemma isUnit_off (h : IsLogChart f D x z) (hD : IsClosed D) (hx : x ∉ D) (i : ι) :
    IsUnit (z i) := by
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top] at hx
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) hx

lemma associated (h : IsLogChart f D x z) (hc : (vanishingIdeal (Closeds.closure D)).IsCartier) :
    Associated (boundarySection D x) (∏ i, z i) := by
  obtain ⟨u, hu, e⟩ := exists_unit_of_span_eq ((cuts_boundary hc).regular hc x)
    (((cuts_boundary hc).stalk x).symm.trans h.eqn)
  exact ⟨hu.unit, (mul_comm _ _).trans e⟩

open Filter Topology

lemma eventually (w : ι → X.Raw) (h : IsLogChart f D x fun i => w i x)
    (hw : ∀ i, X.RegAt x (w i)) (hc : (vanishingIdeal (Closeds.closure D)).IsCartier) :
    ∀ᶠ y in 𝓝 x, IsLogChart f D y fun i => w i y := by
  have hr : X.RegAt x (∏ i, w i) := (X.regAtSubring x).prod_mem fun i _ => hw i
  filter_upwards [h.chart.eventually w hw,
    (hc.fg.fgAt x).eventually_eq (fgAt_span_singleton hr)
      (by rw [Finset.prod_apply]; exact h.eqn)] with y hy he
  exact ⟨hy, by rw [he, Finset.prod_apply]⟩

lemma formallyEtale {k : Type} [CommRing k] {π : X ⟶ Sp k} (h : IsLogChart π D x z) :
    letI := (spOs π x).toAlgebra
    letI := (MvPolynomial.aeval (R := k) z).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial ι k) (X.presheaf.stalk x) := by
  exact (Sp.chart_iff.mp h.chart).2

end IsLogChart

open KaehlerDifferential

omit [Fintype ι] in
private lemma exists_chart_unit {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {φ : R →+* A} {κ : Type} {z : ι → A} {t : κ → A}
    (h : φ.FormalChart (Sum.elim z t)) :
    ∃ t' : κ → A, φ.FormalChart (Sum.elim z t') ∧ ∀ j, IsUnit (t' j) := by
  classical
  let := φ.toAlgebra
  have h' : (algebraMap R A).FormalChart (Sum.elim z t) := h
  have : ∀ j, ∃ a, IsUnit a ∧ KaehlerDifferential.D R A (t j) = KaehlerDifferential.D R A a := by
    intro j
    by_cases hu : IsUnit (t j)
    · exact ⟨_, hu, rfl⟩
    · have hv := IsLocalRing.isUnit_or_isUnit_of_add_one
        (show (t j + 1) + -(t j) = 1 by simp)
      exact ⟨_, hv.resolve_right (fun h' => hu (by simpa using h'.neg)), by simp⟩
  choose t' ht' hd using this
  refine ⟨t', RingHom.FormalChart.of_basis h'.formallySmooth h'.basis ?_, ht'⟩
  intro i
  rw [h'.basis_apply]
  cases i
  · rfl
  · exact hd _

open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (active)

lemma stalk_prod_active (I : ι → X.IdealSheafData) [Fintype (active x I)]
    {z : active x I → X.presheaf.stalk x}
    (hz : ∀ i : active x I, (I i).stalk x = Ideal.span {z i}) :
    (∏ i, I i).stalk x = Ideal.span {∏ i, z i} := by
  classical
  rw [stalk_prod, ← Ideal.prod_span_singleton]
  let s := Finset.univ.filter fun i => x ∈ (I i).support
  rw [← Finset.prod_subset (Finset.subset_univ s), Finset.prod_subtype s
    (p := fun i => x ∈ (I i).support) (by simp [s])]
  · exact Finset.prod_congr rfl fun i _ => hz i
  · intro i _ hi
    have : x ∉ (I i).support := fun h => hi (by simp [s, h])
    rw [mem_support_iff_stalk_ne_top, not_ne_iff] at this
    rw [this, Ideal.one_eq_top]

/-- Complete boundary coordinates to a full chart with units as the added coordinates. -/
lemma extends_logChart {z : ι → X.presheaf.stalk x} (h : f.Coord x z)
    (he : (vanishingIdeal (Closeds.closure D)).stalk x = Ideal.span {∏ i, z i}) :
    ∃ (κ : Type) (_ : Fintype κ) (t : κ → X.presheaf.stalk x),
      IsLogChart f D x (Sum.elim z t) := by
  obtain ⟨t0, h0⟩ := h.exists_chart
  obtain ⟨t, ht, hu⟩ := exists_chart_unit h0.formal
  have : IsUnit (∏ j, t j) :=
    Finset.prod_induction t IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => hu _)
  refine ⟨_, inferInstance, t, ⟨h0.fpAt, ht⟩, ?_⟩
  rw [Fintype.prod_sum_type]
  exact he.trans (Ideal.span_singleton_mul_right_unit this _).symm

/-- A relative SNC boundary over a reduced base has a logarithmic chart at every point. -/
lemma SNC.exists_logChart [IsReduced S] {n : ℕ} (h : SNC f D) (x : X) (hn : f.rdim x = n) :
    ∃ z : Fin n → X.presheaf.stalk x, IsLogChart f D x z := by
  classical
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  let := Fintype.ofFinite ι
  obtain ⟨z, hz, e⟩ := hs.coord x
  obtain ⟨κ, _, t, ht⟩ := extends_logChart (D := D) hz (by
    rw [boundaryIdeal_eq_prod hs hD]
    exact stalk_prod_active I e)
  exact ⟨_, ht.reindex (_root_.Finite.equivFinOfCardEq (ht.chart.rdim.symm.trans hn)).symm⟩

open Filter Topology AbcDConjecture.Transcendence LineBundle

lemma exists_unit_frame (L : X.Line) {a : X.presheaf.stalk x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, L.RegAt x u.val ∧ u.val x = a := by
  classical
  obtain ⟨s, hs, rfl⟩ := L.sheets.exists_regAt a
  let t : X.Raw := fun y => if IsUnit (s y) then s y else 1
  have ht : IsUnit t :=
    Pi.isUnit_iff.mpr fun y => by dsimp [t]; split <;> simp_all only [isUnit_one]
  exact ⟨ht.unit, RegAt.congr (L := L) hs ((RegAt.eventually_isUnit hs ha).mono
    fun _ hy => (ite_eq_left hy).symm), ite_eq_left ha⟩

lemma exists_raw_unit [IsIntegral X] {a : X.presheaf.stalk x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, X.RegAt x u.val ∧
      X.atGen u.val = algebraMap (X.presheaf.stalk x) X.functionField a := by
  obtain ⟨u, hu, rfl⟩ := exists_unit_frame 1 ha
  have hr : X.RegAt x u.val := RegAt.scheme hu
  exact ⟨u, hr, hr.toFn.symm⟩

variable [IsIntegral X]

omit [Fintype ι] in
/-- The generic values of the chart coordinates are again chart coordinates. -/
lemma chart_atGen [Finite ι] {z : ι → X.presheaf.stalk x} (h : f.Chart x z) :
    f.Chart (genericPoint X) (algebraMap (X.presheaf.stalk x) X.functionField ∘ z) := by
  choose s hs he using fun i => X.exists_regAt (z i)
  have he' : (fun i => s i x) = z := funext he
  subst z
  have hg : genericPoint X ⤳ x := (genericPoint_spec X).specializes trivial
  have e : (algebraMap (X.presheaf.stalk x) X.functionField ∘ (fun i => s i x)) =
      fun i => s i (genericPoint X) := funext fun i => (hs i).toFn
  rw [e]
  exact (h.eventually s hs).filter_mono hg |>.self_of_nhds

omit [Fintype ι] in
lemma chart_formal_atGen [Finite ι] {k : Type} [Field k] {π : X ⟶ Sp k}
    {z : ι → X.presheaf.stalk x} (h : π.Chart x z) :
    (spFn π).FormalChart (algebraMap (X.presheaf.stalk x) X.functionField ∘ z) := by
  -- Both scalar maps are identified with the `Spec.preimage` of
  -- `X.fromSpecStalk (genericPoint X) ≫ π`.
  exact (Sp.chart_iff.mp (chart_atGen h)).2

lemma IsLogChart.toFn_ne_zero {z : ι → X.presheaf.stalk x} (h : IsLogChart f D x z) (i : ι) :
    algebraMap (X.presheaf.stalk x) X.functionField (z i) ≠ 0 :=
  (map_ne_zero_iff _ (X.toFn_injective x)).mpr (h.ne_zero i)

/-- Logarithmic derivatives of the chart coordinates form a basis at the generic point. -/
lemma IsLogChart.dlog_basis {k : Type} [Field k] {π : X ⟶ Sp k}
    {z : ι → X.presheaf.stalk x} (h : IsLogChart π D x z) :
    letI := (spFn π).toAlgebra
    ∃ e : Module.Basis ι X.functionField Ω[X.functionField⁄k], ∀ i,
      let a := algebraMap (X.presheaf.stalk x) X.functionField (z i)
      e i = a⁻¹ • KaehlerDifferential.D k X.functionField a := by
  let := (spFn π).toAlgebra
  have hc : (algebraMap k X.functionField).FormalChart
      (algebraMap (X.presheaf.stalk x) X.functionField ∘ z) := chart_formal_atGen h.chart
  refine ⟨hc.basis.isUnitSMul (fun i => (isUnit_iff_ne_zero.mpr (h.toFn_ne_zero i)).inv), ?_⟩
  intro i
  rw [Module.Basis.isUnitSMul_apply, hc.basis_apply]
  rfl

end AbcDConjecture.Vojta.Geometry
