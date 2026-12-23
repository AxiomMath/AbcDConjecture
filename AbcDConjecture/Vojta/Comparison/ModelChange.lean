/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Defs.Basic
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Comparison.Reduction
import AbcDConjecture.Vojta.Geometry.Counting.Arithmetic
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import AbcDConjecture.Vojta.Geometry.Counting.LocalComparison
import AbcDConjecture.Vojta.Geometry.Lang.SpreadingMorphisms
import AbcDConjecture.Vojta.Geometry.Scheme.Separated
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Bases
import Mathlib.Topology.Continuous
import Mathlib.Topology.Maps.Basic

/-!
# Independence of the counting model

Spreading maps of generic fibres gives maps on generic neighbourhoods of the models.
Continuity transports boundary contact in the forward direction. Applying the construction in
both directions compares contact without having to choose mutually inverse spreadings.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
open AbcDConjecture.Transcendence.Arith (FinPlace Place)
open scoped nonZeroDivisors

namespace AbcDConjecture.Vojta.Comparison

/-- A spreading of a map on the generic fibre sends every specialized boundary into the
closure of the corresponding image. The same generic neighbourhood works for all boundaries. -/
public lemma exists_spread_boundary_hom {K : Type} [Field K] {S X Y T G : Scheme.{0}}
    [IsIntegral S] [IsLocallyNoetherian S] {η : Spec (.of K) ⟶ S}
    {x : X ⟶ S} [LocallyOfFiniteType x] [QuasiCompact x]
    {f : G ⟶ X} {p : G ⟶ Spec (.of K)} (hη : Geometry.IsGenericInclusion η)
    (sq : IsPullback f p x η) (y : Y ⟶ T) [LocallyOfFinitePresentation y] (z : X ⟶ T)
    (a : G ⟶ Y) (ha : a ≫ y = f ≫ z) :
    ∃ (U : S.Opens) (_ : genericPoint S ∈ U)
      (r : G ⟶ (x ⁻¹ᵁ U).toScheme) (b : (x ⁻¹ᵁ U).toScheme ⟶ Y),
      r ≫ (x ⁻¹ᵁ U).ι = f ∧ r ≫ b = a ∧ b ≫ y = (x ⁻¹ᵁ U).ι ≫ z ∧
      ∀ D : Set G, (x ⁻¹ᵁ U).ι ⁻¹' closure (f '' D) ⊆ b ⁻¹' closure (a '' D) := by
  obtain ⟨U, -, hU, r, b, hr, hb, hby⟩ := Geometry.Lang.spreadHom hη sq y z a ha
    (U₀ := ⊤) trivial
  refine ⟨U, hU, r, b, hr, hb, hby, fun D => ?_⟩
  have hf : f '' D = (x ⁻¹ᵁ U).ι '' (r '' D) := by
    rw [Set.image_image, ← hr]
    rfl
  have hba : a '' D = b '' (r '' D) := by
    rw [Set.image_image, ← hb]
    rfl
  rw [hf, hba, ← (x ⁻¹ᵁ U).ι.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image]
  exact closure_subset_preimage_closure_image b.continuous

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Spec (.of K)}

private lemma exists_countingModelHom (M N : CountingModel π) :
    ∃ (U : (Spec (.of ((M.S₀ : Set (FinPlace K)).integer K))).Opens)
      (_ : genericPoint _ ∈ U) (r : X ⟶ (M.model ⁻¹ᵁ U).toScheme)
      (b : (M.model ⁻¹ᵁ U).toScheme ⟶ N.Y),
      r ≫ (M.model ⁻¹ᵁ U).ι = M.j ∧ r ≫ b = N.j ∧
      ∀ D : Set X, (M.model ⁻¹ᵁ U).ι ⁻¹' closure (M.j '' D) ⊆ b ⁻¹' closure (N.j '' D) := by
  let A := (M.S₀ : Set (FinPlace K)).integer K
  let B := (N.S₀ : Set (FinPlace K)).integer K
  have := Geometry.countingBase_finiteType M.S₀
  have := Geometry.countingBase_finiteType N.S₀
  have := Algebra.FiniteType.isNoetherianRing ℤ A
  have := M.proper
  have := N.proper
  let η := Spec.algebraMap A K
  have : IsPreimmersion η := .of_isLocalization (nonZeroDivisors A)
  have : IsDominant η := Geometry.dominant_SpecMap _ (IsFractionRing.injective A K)
  have hη := Geometry.IsGenericInclusion.of_isDominant η
  let q := Spec.algebraMap ℤ B
  have : LocallyOfFiniteType q := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  -- Work over `Spec ℤ`, so the two models need not start with the same ring of integers.
  let y := N.model ≫ q
  have : LocallyOfFiniteType y := inferInstanceAs (LocallyOfFiniteType (N.model ≫ q))
  have : LocallyOfFinitePresentation y :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  obtain ⟨U, hU, r, b, hr, hb, -, hB⟩ := exists_spread_boundary_hom hη M.genericFibre y
    (specZIsTerminal.from M.Y) N.j (specZIsTerminal.hom_ext _ _)
  exact ⟨U, hU, r, b, hr, hb, hB⟩

private lemma exists_primes_for_open (M : CountingModel π)
    (U : (Spec (.of ((M.S₀ : Set (FinPlace K)).integer K))).Opens) (hU : genericPoint _ ∈ U) :
    ∃ s : Set Nat.Primes, s.Finite ∧
      ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] (x : Pt π F) (w : FinPlace F),
        w.resPrime ∉ s → Good M w ∧
        ∀ (y : Spec (.of (w.valuation F).valuationSubring) ⟶ M.Y),
          Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ y = x.val ≫ M.j →
          Set.range y ⊆ Set.range (M.model ⁻¹ᵁ U).ι := by
  let A := (M.S₀ : Set (FinPlace K)).integer K
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open hU U.isOpen
  have hn : (f : K) ≠ 0 := by
    change f ∉ (genericPoint (Spec (.of A))).asIdeal at hf
    intro h
    exact hf ((Subtype.ext h : f = 0).symm ▸ (genericPoint (Spec (.of A))).asIdeal.zero_mem)
  let E : Set (FinPlace K) := ↑M.S₀ ∪ {v | v.abv (f : K) ≠ 1}
  have hE : E.Finite := M.S₀.finite_toSet.union
    (eventually_cofinite.mp (Place.eventually_iff_fin.mp (Place.eventually_one hn)))
  refine ⟨FinPlace.resPrime '' E, hE.image _, ?_⟩
  intro F _ _ _ x w hw
  have hEw : w.comap (algebraMap K F) ∉ E := by
    intro h
    exact hw ⟨_, h, FinPlace.resPrime_comap _ _⟩
  refine ⟨?_, ?_⟩
  · intro v hv e
    apply hEw
    exact Or.inl ((IsDedekindDomain.HeightOneSpectrum.ext
      ((FinPlace.comap_asIdeal _ _).trans e) : w.comap (algebraMap K F) = v).symm ▸ hv)
  intro y hy
  -- The generic-fibre equation determines the base coordinates in the field of fractions.
  let R := (w.valuation F).valuationSubring
  let β := (Spec.preimage (y ≫ M.model)).hom
  have hβ : R.subtype.comp β = (algebraMap K F).comp A.val.toRingHom := by
    have h : Spec.map (CommRingCat.ofHom (R.subtype.comp β)) =
        Spec.map (CommRingCat.ofHom ((algebraMap K F).comp A.val.toRingHom)) := by
      rw [show Spec.map (CommRingCat.ofHom (R.subtype.comp β)) =
        Spec.map (CommRingCat.ofHom R.subtype) ≫ Spec.map (Spec.preimage (y ≫ M.model)) from
          Spec.map_comp _ _, Spec.map_preimage, ← Category.assoc, hy, Category.assoc,
        M.genericFibre.w, ← Category.assoc, x.property]
      exact (Spec.map_comp _ _).symm
    have h' := congrArg (fun g => (Spec.preimage g).hom) h
    simp only [Spec.preimage_map] at h'
    exact h'
  have hv : w.abv (algebraMap K F (f : K)) = 1 := by
    rw [← FinPlace.abv_comap]
    by_contra h
    exact hEw (Or.inr h)
  have hu : IsUnit (β f) := (Geometry.val_unit w (β f)).mpr (by
    change 1 ≤ w.abv ((R.subtype.comp β) f)
    rw [hβ]
    exact hv.ge)
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨t, rfl⟩
  change M.model (y t) ∈ U
  apply hsub
  rw [← Scheme.Hom.comp_apply, ← Spec.map_preimage (y ≫ M.model)]
  change β f ∉ t.asIdeal
  intro h
  exact t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)

private lemma exists_hit_imp (M N : CountingModel π) :
    ∃ s : Set Nat.Primes, s.Finite ∧
      ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] (D : Set X)
        (x : Pt π F) (w : FinPlace F), w.resPrime ∉ s →
        Good M w ∧ (Good N w → Hit M D x w → Hit N D x w) := by
  obtain ⟨U, hU, r, b, hr, hb, hB⟩ := exists_countingModelHom M N
  obtain ⟨s, hs, h⟩ := exists_primes_for_open M U hU
  refine ⟨s, hs, ?_⟩
  intro F _ _ _ D x w hw
  obtain ⟨hM, hU'⟩ := h x w hw
  refine ⟨hM, ?_⟩
  rintro hN ⟨-, y, hy, hC⟩
  let R := (w.valuation F).valuationSubring
  let d := Spec.map (CommRingCat.ofHom R.subtype)
  let z := IsOpenImmersion.lift (M.model ⁻¹ᵁ U).ι y (hU' y hy)
  have hz : z ≫ (M.model ⁻¹ᵁ U).ι = y := IsOpenImmersion.lift_fac ..
  have hzr : d ≫ z = x.val ≫ r := by
    rw [← cancel_mono (M.model ⁻¹ᵁ U).ι, Category.assoc, hz, hy, Category.assoc, hr]
  have hzb : d ≫ (z ≫ b) = x.val ≫ N.j := by
    rw [← Category.assoc, hzr, Category.assoc, hb]
  apply (N.contact_iff D x hN (z ≫ b) hzb).mpr
  apply hB D
  change (z ≫ (M.model ⁻¹ᵁ U).ι) (IsLocalRing.closedPoint R) ∈ closure (M.j '' D)
  rwa [hz]

/-- Outside one finite set of rational primes, two counting models give identical contact tests,
for every field of values, every point and every boundary. -/
public lemma exists_hit_iff (M N : CountingModel π) :
    ∃ s : Set Nat.Primes, s.Finite ∧
      ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] (D : Set X)
        (x : Pt π F) (w : FinPlace F), w.resPrime ∉ s → (Hit M D x w ↔ Hit N D x w) := by
  obtain ⟨s, hs, h⟩ := exists_hit_imp M N
  obtain ⟨t, ht, h'⟩ := exists_hit_imp N M
  refine ⟨s ∪ t, hs.union ht, ?_⟩
  intro F _ _ _ D x w hw
  obtain ⟨hM, hMN⟩ := h D x w (fun he => hw (Or.inl he))
  obtain ⟨hN, hNM⟩ := h' D x w (fun he => hw (Or.inr he))
  exact ⟨hMN hN, hNM hM⟩

private lemma finite_local {F : Type} [Field F] [NumberField F] [Algebra K F]
    (M : CountingModel π) (D : Set X) (hD : IsClosed D) (x : Pt π F)
    (hx : x.val (IsLocalRing.closedPoint F) ∉ D) :
    Function.HasFiniteSupport (M.localCount D x) := by
  classical
  refine ((finite_contact M x D hD hx).image Place.fin).subset ?_
  intro v hv
  cases v with
  | inf w => exact (hv rfl).elim
  | fin w =>
    refine ⟨w, ?_, rfl⟩
    by_contra h
    exact hv (ite_eq_right h)

/-- The `ArithmeticFacts.changeCount` field: changing counting models changes the count off
the boundary by a bounded amount, uniformly in the field of values. -/
public theorem changeCount (M N : CountingModel π) (D : Set X) (hD : IsClosed D) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] (x : Pt π F),
      x.val (IsLocalRing.closedPoint F) ∉ D → |count M D x - count N D x| ≤ C := by
  classical
  obtain ⟨s, hs, h⟩ := exists_hit_iff M N
  let t : Set (Option Nat.Primes) := some '' s
  have ht : t.Finite := hs.image _
  refine ⟨∑ᶠ b, t.indicator CountingModel.cap b, ?_⟩
  intro F _ _ _ x hx
  have he (v : Place F) (hv : v.base ∉ t) : M.localCount D x v = N.localCount D x v := by
    cases v with
    | inf w => rfl
    | fin w =>
      have hw : w.resPrime ∉ s := fun hws => hv ⟨_, hws, rfl⟩
      exact if_congr (h D x w hw) rfl rfl
  have hM := finite_local M D hD x hx
  have hN := finite_local N D hD x hx
  exact abs_sub_le_iff.mpr
    ⟨CountingModel.count_sub_le hM hN ht he,
      CountingModel.count_sub_le hN hM ht (fun v hv => (he v hv).symm)⟩

end AbcDConjecture.Vojta.Comparison
