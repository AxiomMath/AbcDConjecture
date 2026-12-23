/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Spectral.Basic
import AbcDConjecture.Vojta.Geometry.Counting.Arithmetic
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import AbcDConjecture.Vojta.Geometry.Counting.LocalComparison
import AbcDConjecture.Vojta.Geometry.Counting.TruncatedCount
import AbcDConjecture.Vojta.Geometry.Height.AdelicBound
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Geometry.Height.WeilProperties
import AbcDConjecture.Vojta.Geometry.Scheme.Separated
import AbcDConjecture.Vojta.Noetherian
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Finsupp.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Spectral.Prespectral

/-!
# Truncated counting at moving places

At moving finite places, the constructible limit of the reductions is the arithmetic center.
This identifies model contact with boundary membership, and gives functoriality of truncated
counts up to a uniform bounded error.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Filter IsDedekindDomain NumberField Topology TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme (Hom.pt pt Raw RegAt unitOpen)
open AbcDConjecture.Transcendence
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.CountingModel

open Geometry

/-- At a finite place an integral extension records the reduction at its closed point. -/
private def ReducesAt {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (x : pt X F) (v : Place F) (d : X) : Prop :=
  ∃ w : FinPlace F, v = .fin w ∧
    ∃ y : pt X (w.valuation F).valuationSubring,
      y.map (w.valuation F).valuationSubring.subtype = x ∧ y.support = d

private lemma ReducesAt.specializes {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    {x : pt X F} {v : Place F} {d : X} (h : ReducesAt x v d) : x.support ⤳ d := by
  obtain ⟨_, _, y, rfl, rfl⟩ := h
  exact y.specializes_support_map _

private lemma ReducesAt.eval {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    {x : pt X F} {v : Place F} {d : X} (h : ReducesAt x v d) {s : Raw X} (hs : RegAt X d s) :
    v.abv (x.eval s) ≤ 1 ∧ (IsUnit (s d) ↔ 1 ≤ v.abv (x.eval s)) := by
  obtain ⟨w, rfl, y, rfl, rfl⟩ := h
  rw [y.eval_map_of_reg _ _ hs]
  exact ⟨(mem_finRing w _).mp (y.eval s).property,
    (isUnit_map_iff y.evalOs _).symm.trans (val_unit w (y.eval s))⟩

variable {X : Scheme.{0}} {I : Type} {u : Ultrafilter I}

private lemma eventually_mem_open_iff [NoetherianSpace X] {d : I → X} {c : X}
    (lim : Spectral.IsLimit (u.map d) c) {s : Set X} (hs : IsOpen s) :
    ∀ᶠ i in u, c ∈ s ↔ d i ∈ s := by
  have e : c ∈ s ↔ ∀ᶠ i in u, d i ∈ s := lim hs (NoetherianSpace.isCompact _)
  by_cases h : c ∈ s
  · exact (e.mp h).mono fun _ hi => iff_of_true h hi
  · exact (Ultrafilter.eventually_not.mpr (mt e.mpr h)).mono fun _ hi => iff_of_false h hi

variable {F : I → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

/-- The constructible limit of reductions along moving places is a center. -/
private lemma center_limit [NoetherianSpace X] {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)}
    (mv : Tendsto (fun i => (v i).base) u cofinite)
    {d : I → X} (h : ∀ᶠ i in u, ReducesAt (x i) (v i) (d i))
    {c : X} (lim : Spectral.IsLimit (u.map d) c) : IsCenter u x v c := by
  have lim' : Tendsto d u (𝓝 c) := lim.le_nhds
  constructor
  · rw [tendsto_nhds]
    intro s hs hc
    filter_upwards [h, lim'.eventually (hs.mem_nhds hc)] with i hi he
    exact hi.specializes.mem_open hs he
  · intro s hs
    refine ⟨0, ?_⟩
    filter_upwards [h, lim'.eventually hs.eventually] with i hi he
    simpa only [Finsupp.zero_apply, Real.exp_zero] using (hi.eval he).1
  · intro s hs
    have ev : ∀ᶠ i in u, IsUnit (s c) ↔ 1 ≤ (v i).abv ((x i).eval s) := by
      filter_upwards [h, lim'.eventually hs.eventually,
        eventually_mem_open_iff lim (unitOpen X s).isOpen] with i hi he hp
      rw [← (hi.eval he).2, ← hs.mem_unitOpen, ← he.mem_unitOpen]
      exact hp
    constructor
    · intro hu
      refine ⟨0, ev.mono fun _ he => ?_⟩
      simpa only [Finsupp.zero_apply, neg_zero, Real.exp_zero] using he.mp hu
    · rintro ⟨C, hC⟩
      have hz : ∀ᶠ b in cofinite, C b = 0 := C.hasFiniteSupport
      obtain ⟨i, he, hi, hz⟩ := (ev.and (hC.and (mv.eventually hz))).exists
      rw [hz, neg_zero, Real.exp_zero] at hi
      exact he.mpr hi

variable {K : Type} [Field K] [NumberField K] {π : X ⟶ Spec (.of K)}

private lemma eventually_good (M : CountingModel π) (x : ∀ i, pt X (F i))
    {v : ∀ i, Place (F i)} (mv : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, ∃ w : FinPlace (F i), v i = .fin w ∧
      letI := (Spec.preimage ((x i).hom ≫ π)).hom.toAlgebra
      Good M w := by
  let b := fun w : FinPlace K => some w.resPrime
  have hs := (M.S₀.finite_toSet.image b).insert none
  filter_upwards [mv.eventually hs.eventually_cofinite_notMem] with i hi
  cases e : v i with
  | inf w => exact (hi (by rw [e, Place.base_inf]; exact Set.mem_insert _ _)).elim
  | fin w =>
    let := (Spec.preimage ((x i).hom ≫ π)).hom.toAlgebra
    refine ⟨w, rfl, fun z hz he => ?_⟩
    have hwz : w.comap (algebraMap K (F i)) = z :=
      HeightOneSpectrum.ext ((FinPlace.comap_asIdeal _ _).trans he)
    apply hi (Set.mem_insert_of_mem _ ⟨z, hz, ?_⟩)
    simp [e, b, ← hwz]

private lemma noetherian (M : CountingModel π) : AlgebraicGeometry.IsNoetherian M.Y := by
  have := M.proper
  have := countingBase_finiteType M.S₀
  have := Algebra.FiniteType.isNoetherianRing ℤ ((M.S₀ : Set (FinPlace K)).integer K)
  exact isNoetherian_of_finiteType M.model

/-- At moving places the reduction meets the closure of a closed boundary precisely when the
center lies in the original boundary. -/
theorem center (M : CountingModel π) {D : Set X} (hD : IsClosed D)
    {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)} {c : X} (hc : IsCenter u x v c)
    (mv : Tendsto (fun i => (v i).base) u cofinite) :
    ∀ᶠ i in u, ∀ w : FinPlace (F i), v i = .fin w →
      letI := (Spec.preimage ((x i).hom ≫ π)).hom.toAlgebra
      Hit M D (⟨(x i).hom, (Spec.map_preimage _).symm⟩ : Pt π (F i)) w ↔ c ∈ D := by
  have := M.proper
  have := M.noetherian
  have := sep_of_sep M.model
  have good := M.eventually_good x mv
  have ev : ∀ᶠ i in u, ∃ d, ReducesAt (Hom.pt M.j (x i)) (v i) d := by
    refine good.mono ?_
    rintro i ⟨w, e, hw⟩
    let := (Spec.preimage ((x i).hom ≫ π)).hom.toAlgebra
    let z : Pt π (F i) := ⟨(x i).hom, (Spec.map_preimage _).symm⟩
    obtain ⟨y, hy, -⟩ := M.extension z hw
    exact ⟨_, w, e, ⟨y⟩, pt.ext hy, rfl⟩
  obtain ⟨d, hd⟩ := ev.choice
  have : SpectralSpace M.Y := ⟨⟩
  have lim := Spectral.isLimit_lim (u.map d)
  rw [centerSpec.unique (center_limit mv hd lim) (hc.map M.j)] at lim
  have test := eventually_mem_open_iff lim (s := (closure (M.j '' D))ᶜ)
    isClosed_closure.isOpen_compl
  filter_upwards [good, hd, test] with i hi h t w e
  obtain ⟨w', e', hw⟩ := hi
  cases Place.fin.inj (e.symm.trans e')
  obtain ⟨w', e', y, hy, hy'⟩ := h
  cases Place.fin.inj (e.symm.trans e')
  let := (Spec.preimage ((x i).hom ≫ π)).hom.toAlgebra
  let z : Pt π (F i) := ⟨(x i).hom, (Spec.map_preimage _).symm⟩
  change Hit M D z w ↔ c ∈ D
  rw [M.contact_iff D z hw y.hom (congrArg pt.hom hy)]
  change y.support ∈ closure (M.j '' D) ↔ c ∈ D
  rw [hy', ← not_iff_not.mp t]
  exact Set.ext_iff.mp (M.preimage_boundary D hD) c

variable {Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}

/-- Infinitely many rational places with a discrepancy would give a moving family along which
both models test contact at the same center. -/
private lemma finite_bad (M : CountingModel π) (N : CountingModel q)
    (f : Y ⟶ X) {D : Set X} (hD : IsClosed D) :
    {b | ∃ (E : Type) (_ : Field E) (_ : NumberField E) (y : pt Y E) (w : FinPlace E),
      some w.resPrime = b ∧ ¬
        ((letI := (Spec.preimage ((Hom.pt f y).hom ≫ π)).hom.toAlgebra
          Hit M D ⟨(Hom.pt f y).hom, (Spec.map_preimage _).symm⟩ w) ↔
         (letI := (Spec.preimage (y.hom ≫ q)).hom.toAlgebra
          Hit N (f ⁻¹' D) ⟨y.hom, (Spec.map_preimage _).symm⟩ w))}.Finite := by
  classical
  generalize hs : Set.ofPred _ = s
  by_contra hi
  have : Infinite s := Set.infinite_coe_iff.mpr hi
  choose E ff nf y w hw bad using (fun b : s => (Set.ext_iff.mp hs b).mpr b.property)
  let u := Ultrafilter.of (cofinite (α := s))
  let v (b : s) : Place (E b) := .fin (w b)
  have mv : Tendsto (fun b => (v b).base) u cofinite := by
    simp_rw [v, Place.base_fin, hw]
    exact Subtype.val_injective.tendsto_cofinite.mono_left (Ultrafilter.of_le _)
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) N.genericFibre N.proper
  obtain ⟨c, hc⟩ := centerSpec.exists_center q u y v
  obtain ⟨b, hb, hb'⟩ := ((M.center hD (hc.map f) mv).and
    (N.center (hD.preimage f.continuous) hc mv)).exists
  exact bad b ((hb (w b) rfl).trans (hb' (w b) rfl).symm)

/-- Pulling back a closed boundary changes the truncated count by a uniformly bounded amount,
independent of the chosen point and number field. Each count uses the algebra structure induced
by the point and the corresponding base projection. -/
theorem pull (M : CountingModel π) (N : CountingModel q)
    (f : Y ⟶ X) {D : Set X} (hD : IsClosed D) :
    ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] (y : pt Y E),
      f y.support ∉ D → |countingValue N (f ⁻¹' D) y - countingValue M D (Hom.pt f y)| ≤ C := by
  classical
  have hs := finite_bad M N f hD
  set s := Set.ofPred _
  refine ⟨∑ᶠ b, s.indicator cap b, ?_⟩
  intro E _ _ y hy
  -- The two projections can induce different K-algebra structures on the same field E.
  let x := Hom.pt f y
  let aM := (Spec.preimage (x.hom ≫ π)).hom.toAlgebra
  let aN := (Spec.preimage (y.hom ≫ q)).hom.toAlgebra
  let xM : @Pt X K _ π E _ aM := ⟨x.hom, (Spec.map_preimage _).symm⟩
  let yN : @Pt Y K _ q E _ aN := ⟨y.hom, (Spec.map_preimage _).symm⟩
  let m := letI := aM; M.localCount D xM
  let n := letI := aN; N.localCount (f ⁻¹' D) yN
  have h (v : Place E) (hv : v.base ∉ s) : m v = n v := by
    cases v with
    | inf _ => rfl
    | fin w =>
      refine if_congr ?_ rfl rfl
      by_contra ne
      exact hv ⟨E, inferInstance, inferInstance, y, w, rfl, ne⟩
  have hM : Function.HasFiniteSupport m := by
    let := aM
    exact M.finite_localCount D hD xM hy
  have hN : Function.HasFiniteSupport n := by
    let := aN
    exact N.finite_localCount (f ⁻¹' D) (hD.preimage f.continuous) yN hy
  exact abs_sub_le_iff.mpr
    ⟨count_sub_le (a := aN) (b := aM) (x := yN) (y := xM) hN hM hs (fun v hv => (h v hv).symm),
      count_sub_le (a := aM) (b := aN) (x := xM) (y := yN) hM hN hs h⟩

end AbcDConjecture.Vojta.CountingModel
