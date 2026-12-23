/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationRing
import AbcDConjecture.Transcendence.Geo.Log.Pole
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.PD
import AbcDConjecture.Vojta.Geometry.Birational.BigPullback
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sober

/-!
# Hartogs and descent along a proper birational morphism

A proper birational map is an isomorphism near points of the integral target
whose stalks are valuation rings. On a normal locally Noetherian integral
scheme, sections of a line bundle extend from any open containing all DVR
stalks. Together these properties give descent of effectivity and bigness.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry (Sp)

namespace AbcDConjecture.Vojta

open Geometry

variable {X Y : Scheme.{0}} {f : Y ⟶ X}

/-- A proper birational morphism is an isomorphism near a valuation-ring stalk. -/
lemma Birat.mem_isoLocus_of_valuationRing
    [IsIntegral X] [_root_.AlgebraicGeometry.IsReduced Y] [hp : IsProper f]
    (hf : Birat f) (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ isoLocus f := by
  have hv : ValuativeCriterion f := by
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  obtain ⟨g, hg, -⟩ := existsUnique_lift_of_range_subset_isoLocus (f := f)
    (X.fromSpecStalk (genericPoint X)) (by
      rw [Scheme.range_fromSpecStalk]
      intro y hy
      exact Specializes.mem_open hy (isoLocus f).isOpen hf.genericPoint_mem_isoLocus)
  have sq : CommSq g (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) f
      (X.fromSpecStalk x) := ⟨hg.trans (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _).symm⟩
  obtain ⟨⟨i, -, hi⟩⟩ := (hv.existence ⟨X.presheaf.stalk x, X.functionField, g, _, sq⟩).exists_lift
  obtain ⟨U, hx, j, -, hj⟩ := spread_out_of_isGermInjective' (𝟙 X) f (x := x)
    i (hi.trans (Category.comp_id _).symm)
  rw [Category.comp_id] at hj
  have := Opens.isDominant_ι (U.isOpen.dense ⟨x, hx⟩)
  have := (hf.cancel_right (f := j) (by rw [hj]; exact .of_isOpenImmersion _)).isDominant
  exact range_subset_isoLocus_of_dominant_section hj ⟨⟨x, hx⟩, rfl⟩

namespace Geometry

section

variable [IsIntegral X] [IsLocallyNoetherian X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {L : X.Line} {M : Y.Line}

include hn

/-- Hartogs for sections of line bundles: regular sections over an open containing all DVR
stalks extend to the normal locally Noetherian integral scheme. -/
lemma extends_of_dvr [IsOpenImmersion f]
    (hf : ∀ x : X, IsDiscreteValuationRing (X.presheaf.stalk x) → x ∈ Set.range f)
    {t : Y.Raw} (ht : (f.lineMap L).Reg t) : ∃ s, L.Reg s ∧ f.rawMap s = t := by
  obtain ⟨s, hs, rfl⟩ := LineBundle.exists_of_reg_pull f ht
  have hs' := LineBundle.toMod_regOn.mpr hs
  obtain ⟨v, hv, e⟩ := L.vb.exists_of_dvr
    (fun x ↦ (inferInstance : IsNoetherianRing (X.presheaf.stalk x))) hn (s (genericPoint X))
    (fun x hx ↦ ⟨_, (genericGen x).actMod_regAt (hs' (hf x hx))⟩)
  refine ⟨v, fun x ↦ (LineBundle.toMod_regOn.mp hv) (Set.mem_univ x), ?_⟩
  funext y
  rw [AlgebraicGeometry.Scheme.Hom.rawMap_apply, AlgebraicGeometry.Scheme.Hom.rawMap_apply]
  exact congrArg (f.stalkMap y) ((L.vb (f y)).eq_of_generic
    (hv (Set.mem_univ (f y))) (hs' (Set.mem_range_self y)) e)

/-- Effectivity can be checked on an open containing every DVR stalk. -/
lemma Eff.of_dvr [IsOpenImmersion f]
    (hf : ∀ x : X, IsDiscreteValuationRing (X.presheaf.stalk x) → x ∈ Set.range f)
    (h : Eff (f.lineMap L)) : Eff L := by
  obtain ⟨t, ht, y, hy⟩ := h
  obtain ⟨s, hs, rfl⟩ := extends_of_dvr hn hf ht
  exact ⟨s, hs, f y, (f.isUnit_rawMap _ _).mp hy⟩

variable [_root_.AlgebraicGeometry.IsReduced Y] [IsProper f]

/-- Effectivity descends if the line bundles agree over the isomorphism locus. -/
lemma Eff.descend_birat (hf : Birat f)
    (e : ((f ⁻¹ᵁ isoLocus f).ι.lineMap M).Isomorphic
      ((f ⁻¹ᵁ isoLocus f).ι.lineMap (f.lineMap L)))
    (h : Eff M) : Eff L := by
  apply Eff.of_dvr hn (f := f ∣_ isoLocus f ≫ (isoLocus f).ι)
  · intro x hx
    obtain ⟨y, hy⟩ := (f ∣_ isoLocus f).surjective ⟨x, hf.mem_isoLocus_of_valuationRing x⟩
    exact ⟨y, congrArg (isoLocus f).ι hy⟩
  · have := Opens.isDominant_ι hf.dense_preimage_isoLocus
    rw [morphismRestrict_ι, AlgebraicGeometry.Scheme.Hom.comp_lineMap]
    exact (h.pull _).of_isomorphic e

/-- Rational effectivity descends if the line bundles agree over the isomorphism locus. -/
lemma QEff.descend_birat (hf : Birat f)
    (e : ((f ⁻¹ᵁ isoLocus f).ι.lineMap M).Isomorphic
      ((f ⁻¹ᵁ isoLocus f).ι.lineMap (f.lineMap L)))
    (h : QEff M) : QEff L := by
  obtain ⟨n, hn', h⟩ := h
  exact ⟨n, hn', h.descend_birat hn hf (by simpa only [map_pow] using e.pow n)⟩

end

/-- Effectivity witnessed by a section that is a unit over the isomorphism locus. -/
@[expose] def EffExceptional (f : Y ⟶ X) (M : Y.Line) : Prop :=
  ∃ s : Y.Raw, M.Reg s ∧ ∀ y, f y ∈ isoLocus f → IsUnit (s y)

namespace EffExceptional

variable {M N : Y.Line} {L H : X.Line}

lemma pow (h : EffExceptional f M) (n : ℕ) : EffExceptional f (M ^ n) := by
  obtain ⟨s, hs, hu⟩ := h
  exact ⟨_, hs.pow n, fun y hy ↦ (hu y hy).pow n⟩

lemma pow_div (h : EffExceptional f (M / f.lineMap L)) (n : ℕ) (H : X.Line) :
    EffExceptional f ((M ^ n / f.lineMap H) / f.lineMap (L ^ n / H)) := by
  rw [map_div, map_pow, div_div_div_cancel_right, ← div_pow]
  exact h.pow n

lemma isomorphic (h : EffExceptional f (M / N)) :
    ((f ⁻¹ᵁ isoLocus f).ι.lineMap M).Isomorphic ((f ⁻¹ᵁ isoLocus f).ι.lineMap N) := by
  obtain ⟨s, hs, hu⟩ := h
  have u : IsUnit ((f ⁻¹ᵁ isoLocus f).ι.rawMap s) :=
    Pi.isUnit_iff.mpr fun x ↦ (AlgebraicGeometry.Scheme.Hom.isUnit_rawMap ..).mpr (hu _ x.2)
  apply LineBundle.Isomorphic.symm
  refine ⟨u.unit, ?_⟩
  rw [← (hs.pull _).eq_principal, map_div, div_mul_cancel]

lemma eff [_root_.AlgebraicGeometry.IsReduced Y] [Nonempty Y] [IsSeparated f]
    (h : EffExceptional f M) (hf : Birat f) : Eff M := by
  obtain ⟨s, hs, hu⟩ := h
  obtain ⟨y, hy⟩ := hf.dense_preimage_isoLocus.nonempty
  exact ⟨s, hs, y, hu y hy⟩

variable [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsProper f]
  (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))

include hn

lemma eff_iff (h : EffExceptional f (M / f.lineMap L)) (hf : Birat f) :
    Eff M ↔ Eff L := by
  have := hf.isDominant
  refine ⟨Eff.descend_birat hn hf h.isomorphic, fun hl ↦ ?_⟩
  simpa using (h.eff hf).mul (hl.pull f)

lemma qEff_iff (h : EffExceptional f (M / f.lineMap L)) (hf : Birat f) :
    QEff M ↔ QEff L := by
  have := hf.isDominant
  refine ⟨QEff.descend_birat hn hf h.isomorphic, fun hl ↦ ?_⟩
  simpa using (h.eff hf).qEff.mul (hl.pull f)

lemma big_iff [CompactSpace X]
    (h : EffExceptional f (M / f.lineMap L)) (hf : Birat f) (hh : Big H) :
    Big M ↔ Big L := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  rw [big_iff_exists_eff_div (hh.pull_birat hf), big_iff_exists_eff_div hh]
  exact exists_congr fun n ↦ and_congr_right' ((h.pow_div n H).eff_iff hn hf)

end EffExceptional

/-- The stalks of a scheme smooth over a field are integrally closed. -/
lemma normal_of_smooth {k : Type} [Field k] (π : X ⟶ Sp k) [Smooth π] (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  have := π.isRegularLocalRing x
  have := π.isDomain_os x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (X.presheaf.stalk x)
  infer_instance

end Geometry

end AbcDConjecture.Vojta
