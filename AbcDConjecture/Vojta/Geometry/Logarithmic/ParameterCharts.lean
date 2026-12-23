/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.RegularParameters
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Transcendence.Geo.Smooth.A1
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Ideal.AffineSpace
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Decompose

/-!
# Local charts at a point with a literal crossing equation

Over a perfect field, independent cotangent parameters extend to coordinates on a Zariski
neighborhood of any point. Finitely generated stalk ideals that agree give equal ideals after
shrinking. The simple crossing equation therefore holds on an open neighborhood, not just an étale
cover, and the point need not be closed.
-/

public noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}}

private theorem shrink_eq {I J : X.IdealSheafData} [IsLocallyNoetherian X] {x : X}
    (e : I.stalk x = J.stalk x) :
    ∃ U : X.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := by
  obtain ⟨s, h, ho, hx⟩ := mem_nhds_iff.mp
    ((I.fg.fgAt x).eventually_eq (J.fg.fgAt x) e)
  let U : X.Opens := ⟨s, ho⟩
  refine ⟨U, hx, ext_stalk (fun y => ?_)⟩
  have he : I.stalk (U.ι y) = J.stalk (U.ι y) := h y.property
  rw [stalk_comap, stalk_comap, he]

open AbcDConjecture.AlgebraicGeometry.AffineSpace

variable {k : Type} [Field k] [PerfectField k] {I : X.IdealSheafData}

/-- A literal crossing equation spreads to a product of smoothly transverse coordinate ideals
on an open neighborhood of the point. -/
theorem exists_prod_of_crossing (π : X ⟶ Spec (.of k)) [Smooth π] {x : X}
    (h : Crossing (idealAt I x)) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsOpenImmersion p ∧ x ∈ Set.range p ∧
      ∃ (n : ℕ) (J : Fin n → Y.IdealSheafData), (p ≫ π).SNC J ∧ I.comap p = ∏ j, J j := by
  have := isRegularLocalRing π x
  obtain ⟨n, t, hl, e⟩ := (parameterEquation_iff (I.stalk x)).mp h
  obtain ⟨U, hx, a, _, ha, ht⟩ := (((smoothAt π x).coord_iff_jet t).mpr hl).exists_affineSpace
  let J := fun j : Fin n => (coordIdeal (Spec (.of k)) j).comap a
  have hs : (U.ι ≫ π).SNC J := ha ▸ ((snc_coordIdeal (Fin n) (Spec (.of k))).precomp a)
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  let y : U.toScheme := ⟨x, hx⟩
  let φ : X.presheaf.stalk x →+* U.toScheme.presheaf.stalk y := (U.ι.stalkMap y).hom
  obtain ⟨V, hy, eV⟩ := shrink_eq (I := I.comap U.ι) (J := ∏ j, J j) (x := y) (by
    rw [stalk_comap]
    change (I.stalk x).map φ = _
    rw [e, Ideal.map_span, Set.image_singleton, map_prod,
      ← Ideal.prod_span_singleton, stalk_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show J j = (coordIdeal (Spec (.of k)) j).comap a from rfl, stalk_comap_coordIdeal]
    exact congrArg (fun b : U.toScheme.presheaf.stalk y => Ideal.span {b}) (ht j).symm)
  refine ⟨_, V.ι ≫ U.ι, inferInstance, ⟨⟨_, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc, comap_comp, eV, comap_prod]
  exact ⟨_, _, hs.precomp _, rfl⟩

/-- A crossing at a point gives an open neighborhood with an SNC boundary, on which the
original ideal is already reduced. -/
theorem exists_open_snc_of_crossing (π : X ⟶ Spec (.of k)) [Smooth π] {x : X}
    (h : Crossing (idealAt I x)) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsOpenImmersion p ∧ x ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' I.support) ∧
        I.comap p = vanishingIdeal (Closeds.closure (p ⁻¹' I.support)) := by
  obtain ⟨Y, p, hp, hx, n, J, hs, e⟩ := exists_prod_of_crossing π h
  have hm : ∀ y, y ∈ p ⁻¹' I.support ↔ ∃ j, y ∈ (J j).support := by
    intro y
    change p y ∈ I.support ↔ _
    rw [← mem_support_comap, e, mem_support_prod]
    simp only [Finset.mem_univ, true_and]
  exact ⟨Y, p, hp, hx, ⟨_, J, hs, hm⟩, e.trans (boundaryIdeal_eq_prod hs hm).symm⟩

/-- At a crossing point the ideal is the reduced ideal of its support. -/
theorem crossing_stalk_eq_reduced (π : X ⟶ Spec (.of k)) [Smooth π] {x : X}
    (h : Crossing (idealAt I x)) :
    I.stalk x = (vanishingIdeal (Closeds.closure (I.support : Set X))).stalk x := by
  obtain ⟨_, p, _, ⟨y, rfl⟩, _, e⟩ := exists_open_snc_of_crossing π h
  apply ideal_map_injective p y
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap, e]

/-- At any scheme point satisfying the literal parameter-product equation, complete its
boundary parameters by unit coordinates to a full log chart of the prescribed relative rank. -/
theorem exists_logChart_of_crossing (π : X ⟶ Spec (.of k)) [Smooth π] {x : X}
    (h : Crossing (idealAt I x)) {n : ℕ} (hn : π.rdim x = n) :
    ∃ z : Fin n → X.presheaf.stalk x, IsLogChart π I.support x z := by
  classical
  have := isRegularLocalRing π x
  obtain ⟨m, t, ht, e⟩ := (parameterEquation_iff (I.stalk x)).mp h
  have hc := ((smoothAt π x).coord_iff_jet t).mpr ht
  obtain ⟨κ, _, w, hw⟩ := extends_logChart (D := (I.support : Set X)) hc
    ((crossing_stalk_eq_reduced π h).symm.trans e)
  exact ⟨_, hw.reindex (_root_.Finite.equivFinOfCardEq (hw.chart.rdim.symm.trans hn)).symm⟩

end AbcDConjecture.Vojta.Geometry
