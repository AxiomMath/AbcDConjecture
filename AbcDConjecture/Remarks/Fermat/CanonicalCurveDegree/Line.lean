/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.Plane.Bigness.PowerFrames
import AbcDConjecture.Geometry.Plane.Bigness.UniformizerFrame
import AbcDConjecture.Geometry.Plane.Bigness.VolumeFrames
import AbcDConjecture.Geometry.Plane.Places.LocalDVR
import AbcDConjecture.Geometry.Plane.SmoothPlaces
import AbcDConjecture.Remarks.Fermat.CanonicalCurveDegree.Orders
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalSections
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
import AbcDConjecture.Vojta.Geometry.Numerical.CurveCutLengths
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import AbcDConjecture.Vojta.Geometry.Numerical.DegreeSpec
import AbcDConjecture.Vojta.Geometry.Numerical.FramedDegree
import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! # Degree of the framed canonical line of a smooth projective curve -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw atGen)
open AbcDConjecture.Transcendence.LineBundle
open AbcDConjecture.Vojta.Geometry (canonical)
open AbcDConjecture.Vojta.Geometry.Bridge (sheaf)
open AbcDConjecture.Vojta.Geometry.Numerical
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks.Fermat

private theorem place_ord_unit {k F R : Type} [Field k] [Field F] [Algebra k F]
    [CommRing R] [Algebra R F] (P : Place k F)
    (hreg : ∀ a : F, P.Reg a ↔ a ∈ Set.range (algebraMap R F)) (u : Rˣ) :
    P.ord (algebraMap R F (u : R)) = 0 := by
  have h := (hreg _).mpr ⟨(u : R), rfl⟩
  have h' := (hreg _).mpr ⟨(↑u⁻¹ : R), map_units_inv (algebraMap R F) u⟩
  change 0 ≤ P.ord (algebraMap R F (u : R)) at h
  change 0 ≤ P.ord ((algebraMap R F (u : R))⁻¹) at h'
  rw [P.ord_inv] at h'
  omega

/-- A normalized place measures the length of each nonzero principal quotient of its DVR. -/
private theorem place_ord_eq_length {k F R : Type} [Field k] [Field F] [Algebra k F]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R F] [IsFractionRing R F]
    (P : Place k F) (hreg : ∀ a : F, P.Reg a ↔ a ∈ Set.range (algebraMap R F))
    (a : R) (ha : a ≠ 0) :
    P.ord (algebraMap R F a) = (Module.length R (R ⧸ Ideal.span {a})).toNat := by
  let j := algebraMap R F
  have hj {x : R} (hx : x ≠ 0) : j x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hx
  have hn (x : R) : 0 ≤ P.ord (j x) := (hreg _).mpr ⟨x, rfl⟩
  have hdvd {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) : x ∣ y ↔ P.ord (j x) ≤ P.ord (j y) := by
    rw [← P.reg_div_iff (hj hy) (hj hx), hreg]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, by rw [map_mul, mul_div_cancel_left₀ _ (hj hx)]⟩
    · rintro ⟨b, hb⟩
      refine ⟨b, (IsFractionRing.injective R F) ?_⟩
      rw [map_mul, mul_comm]
      exact ((eq_div_iff (hj hx)).mp hb).symm
  have hunit {x : R} (hx : x ≠ 0) : IsUnit x ↔ P.ord (j x) ≤ 0 := by
    rw [isUnit_iff_dvd_one, hdvd hx one_ne_zero, map_one, P.ord_one]
  obtain ⟨z, hz⟩ := P.exists_ord_one
  obtain ⟨w, hw⟩ := (hreg z).mp (by change 0 ≤ P.ord z; omega)
  have hwOrd : P.ord (j w) = 1 := hw ▸ hz
  have hw₀ : w ≠ 0 := by
    intro he
    simp [he, j, P.ord_zero] at hwOrd
  -- The lift of an order-one element generates the maximal ideal of the stalk.
  have hmax : Ideal.span {w} = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · intro x hx
      have he : x = w := Set.mem_singleton_iff.mp hx
      subst x
      exact (IsLocalRing.mem_maximalIdeal w).mpr
        (fun h ↦ (by omega : ¬ P.ord (j w) ≤ 0) ((hunit hw₀).mp h))
    · intro x hx
      rw [Ideal.mem_span_singleton]
      by_cases hx₀ : x = 0
      · simp [hx₀]
      apply (hdvd hw₀ hx₀).mpr
      have hup : ¬ P.ord (j x) ≤ 0 := fun h ↦ hx ((hunit hx₀).mpr h)
      omega
  let n := (P.ord (j a)).toNat
  have hn' : (n : ℤ) = P.ord (j a) := Int.toNat_of_nonneg (hn a)
  have hp : P.ord (j (w ^ n)) = P.ord (j a) := by
    rw [map_pow, P.ord_pow, hwOrd, mul_one, hn']
  have hpow : Ideal.span {a} = Ideal.span {w ^ n} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
    · exact (hdvd (pow_ne_zero _ hw₀) ha).mpr hp.le
    · exact (hdvd ha (pow_ne_zero _ hw₀)).mpr hp.ge
  rw [hpow, ← Ideal.span_singleton_pow, hmax,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  simpa only [ENat.toNat_natCast] using hn'.symm

variable {K : Type} [Field K] {Y : Scheme.{0}} [IsIntegral Y]

private theorem atGen_ne_zero_of_reg {A : Line Y} {s : Raw Y} (hs : A.Reg s) (hs₀ : s ≠ 0) :
    atGen Y s ≠ 0 := by
  intro h
  exact hs₀ (hs.eq_of_atGen_eq (reg_zero A) (h.trans (map_zero _).symm))

/-- Express a prescribed nonzero rational section as a quotient of regular sections. -/
private theorem exists_fraction (π : Y ⟶ Spec (.of K)) [IsProjective π] (A : Line Y)
    (f : Y.functionField) :
    ∃ (M : Line Y) (s t : Raw Y), (A * M).Reg s ∧ M.Reg t ∧
      atGen Y t ≠ 0 ∧ atGen Y s = f * atGen Y t := by
  obtain ⟨M, s, t, hs, hs₀, ht, ht₀, _⟩ :=
    (isDegree_iff_framed A _).mp (degree_spec π A)
  have hsη := atGen_ne_zero_of_reg hs hs₀
  have htη := atGen_ne_zero_of_reg ht ht₀
  have : IsProper π := IsProjective.isProper π
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨B, hB⟩ := IsProjective.exists_isVeryAmple π
  -- Correct the initial ratio by a rational function, using an ample power to clear denominators.
  obtain ⟨n, u, v, hu, hv, hu₀, hvη⟩ := hB.isAmple.big.ratio (f * atGen Y t / atGen Y s)
  refine ⟨M * B ^ n, s * v, t * u, ?_, ht.mul hu, ?_, ?_⟩
  · simpa only [mul_assoc] using hs.mul hv
  · rw [map_mul]
    exact mul_ne_zero htη hu₀
  · rw [map_mul, map_mul, hvη, ← mul_assoc, mul_comm (atGen Y s), div_mul_cancel₀ _ hsη,
      mul_assoc]

private abbrev ClosedPoints (Y : Scheme.{0}) := {p : Y // IsClosed ({p} : Set Y)}

omit [IsIntegral Y] in
private theorem zeros_eq_finsum_closed (u : Raw Y) (hu : FiniteZeros u) :
    (zeros u : ℤ) = ∑ᶠ p : ClosedPoints Y, ((vanishing u p.1).toNat : ℤ) := by
  change (Nat.castAddMonoidHom ℤ) (∑ᶠ x : Y, (vanishing u x).toNat) = _
  rw [AddMonoidHom.map_finsum _ (hu.finite.subset support_toNat), ← finsum_mem_univ,
    finsum_mem_inter_support_eq' _ _ (Set.range (Subtype.val : ClosedPoints Y → Y)),
    finsum_mem_range Subtype.val_injective]
  · rfl
  · intro x hx
    refine iff_of_true trivial ⟨⟨x, hu.closed x ?_⟩, rfl⟩
    intro he
    exact hx (by simp [he])

variable [IsAlgClosed K]

/-- The place orders of a framed rational section compute the native sheaf degree. -/
private theorem degree_eq_deg_of_orders [Algebra K Y.functionField]
    (π : Y ⟶ Spec (.of K)) [Smooth π] [IsProjective π] (hdim : topologicalKrullDim Y = 1)
    (e : ClosedPoints Y ≃ Place K Y.functionField)
    (hreg : ∀ p (a : Y.functionField), (e p).Reg a ↔
      a ∈ Set.range (algebraMap (Y.presheaf.stalk p.1) Y.functionField))
    (A : Line Y) (f : Y.functionField) (hf : f ≠ 0) (D : Divisor K Y.functionField)
    (hord : ∀ p, (e p).ord (A.coeff p.1 * f) = D (e p)) :
    Vojta.degree (sheaf A) = deg D := by
  obtain ⟨M, s, t, hs, ht, htη, hst⟩ := exists_fraction π A f
  have hsη : atGen Y s ≠ 0 := hst ▸ mul_ne_zero hf htη
  have hs₀ : s ≠ 0 := fun h ↦ hsη (h ▸ map_zero _)
  have ht₀ : t ≠ 0 := fun h ↦ htη (h ▸ map_zero _)
  have hsFin := finiteZeros π hdim.le hs hs₀
  have htFin := finiteZeros π hdim.le ht ht₀
  apply (isDegree_iff π hdim).mp
  refine (isDegree_iff_framed A _).mpr ⟨M, s, t, hs, hs₀, ht, ht₀, ?_⟩
  have hlocal (p : ClosedPoints Y) : D (e p) =
      ((vanishing s p.1).toNat : ℤ) - (vanishing t p.1).toNat := by
    let : IsDiscreteValuationRing (Y.presheaf.stalk p.1) :=
      Plane.curve_closed_stalk_dvr π hdim p.1 p.2
    let j := algebraMap (Y.presheaf.stalk p.1) Y.functionField
    have hsj : j (s p.1) ≠ 0 := by
      rw [(hs p.1).toFn]
      exact mul_ne_zero ((A * M).coeff_ne_zero p.1) hsη
    have htj : j (t p.1) ≠ 0 := by
      rw [(ht p.1).toFn]
      exact mul_ne_zero (M.coeff_ne_zero p.1) htη
    have heq : j (s p.1) = (A.coeff p.1 * f) * j (t p.1) := by
      rw [(hs p.1).toFn, (ht p.1).toFn, coeff_mul, hst]
      ac_rfl
    have hmul := (e p).ord_mul (mul_ne_zero (A.coeff_ne_zero p.1) hf) htj
    have hsn : s p.1 ≠ 0 := fun h ↦ hsj (h ▸ map_zero j)
    have htn : t p.1 ≠ 0 := fun h ↦ htj (h ▸ map_zero j)
    rw [← heq, hord, place_ord_eq_length (e p) (hreg p) (s p.1) hsn,
      place_ord_eq_length (e p) (hreg p) (t p.1) htn] at hmul
    change ((vanishing s p.1).toNat : ℤ) = D (e p) + ((vanishing t p.1).toNat : ℤ) at hmul
    omega
  rw [zeros_eq_finsum_closed s hsFin, zeros_eq_finsum_closed t htFin]
  have hfin (u : Raw Y) (hu : FiniteZeros u) :
      Function.HasFiniteSupport (fun p : ClosedPoints Y ↦ ((vanishing u p.1).toNat : ℤ)) :=
    (hu.finite.preimage Subtype.val_injective.injOn).subset fun p hp hv ↦ hp (by simp [hv])
  rw [← finsum_sub_distrib (hfin s hsFin) (hfin t htFin)]
  calc
    deg D = ∑ᶠ P, D P := deg_apply D |>.trans
      (finsum_eq_sum_of_support_subset D (fun P h ↦ Finsupp.mem_support_iff.mpr h)).symm
    _ = ∑ᶠ p : ClosedPoints Y, D (e p) := by
      rw [← finsum_mem_range e.injective, e.range_eq_univ, finsum_mem_univ]
    _ = _ := finsum_congr hlocal

variable [CharZero K]

private theorem degree_logK_empty_of_local_differential (π : Y ⟶ Spec (.of K)) [Smooth π]
    (hproj : Vojta.Projective π) (hdim : topologicalKrullDim Y = 1) :
    letI := LogDet.fieldScalars π
    let F : Type := Y.functionField
    ∀ (t : F) (D : Divisor K F), KaehlerDifferential.D K F t ≠ 0 →
      (∀ (P : Place K F) (z : F), P.ord z = 1 →
        ∃ b : F, b ≠ 0 ∧ KaehlerDifferential.D K F t = b • KaehlerDifferential.D K F z ∧
          P.ord b = D P) →
      Vojta.degree (Vojta.logK π ∅ (𝟙 Y)) = deg D := by
  let := LogDet.fieldScalars π
  intro F t D hdt horder
  have : IsProjective π := (Vojta.Comparison.projective_iff π).mp hproj
  obtain ⟨hc, ⟨e, hreg⟩, _⟩ := Plane.smooth_curve_places π hproj hdim
  obtain ⟨c, hcInj, hcLocal⟩ := Plane.exists_canonicalVolume_frame π hdim hc
  let f := c (KaehlerDifferential.D K F t)
  have hf : f ≠ 0 := (map_ne_zero_iff c hcInj).mpr hdt
  have hdegree : Vojta.degree (sheaf (canonical π)) = deg D := by
    apply degree_eq_deg_of_orders π hdim e hreg (canonical π) f hf D
    intro p
    obtain ⟨z, hz⟩ := (e p).exists_ord_one
    obtain ⟨b, hb₀, hb, hbOrd⟩ := horder (e p) z hz
    obtain ⟨u, hu, huη⟩ := hcLocal p.1 (e p) z (hreg p) hz
    have hfEq : f = b * atGen Y u.val := by
      dsimp only [f]
      rw [hb, map_smul, smul_eq_mul, huη]
    have heq : (canonical π).coeff p.1 * f =
        algebraMap (Y.presheaf.stalk p.1) F (u.val p.1) * b := by
      rw [hfEq, mul_left_comm, ← hu.toFn, mul_comm]
    obtain ⟨w, hw⟩ := Pi.isUnit_iff.mp u.isUnit p.1
    rw [heq, ← hw, (e p).ord_mul ((w.isUnit.map _).ne_zero) hb₀,
      place_ord_unit (e p) (hreg p) w, zero_add, hbOrd]
  obtain ⟨i⟩ := Plane.represents_empty_logCanonical π
  rw [Vojta.logK, Set.preimage_empty, Category.id_comp]
  exact (Vojta.Comparison.degree_iso i).trans hdegree

/-- The empty-boundary log canonical line of a smooth integral projective curve has degree
`2g - 2`, where `g` is the genus of the curve's function field. -/
theorem degree_logK_empty (π : Y ⟶ Spec (.of K)) [Smooth π]
    (hproj : Vojta.Projective π) (hdim : topologicalKrullDim Y = 1) :
    letI := LogDet.fieldScalars π
    Vojta.degree (Vojta.logK π ∅ (𝟙 Y)) = 2 * (genus K (Y.functionField : Type) : ℤ) - 2 := by
  let := LogDet.fieldScalars π
  obtain ⟨hc, _, _⟩ := Plane.smooth_curve_places π hproj hdim
  let : IsCurve K (Y.functionField : Type) := hc
  obtain ⟨t, D, _, hdt, hdeg, horder⟩ :=
    exists_canonical_divisor_degree (k := K) (F := Y.functionField)
  exact (degree_logK_empty_of_local_differential π hproj hdim t D hdt horder).trans hdeg

end AbcDConjecture.Remarks.Fermat
