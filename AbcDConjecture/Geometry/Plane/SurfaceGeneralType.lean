/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Plane.Adjunction.ChartRatios
import AbcDConjecture.Geometry.Plane.Adjunction.GenericChart
import AbcDConjecture.Geometry.Plane.Adjunction.HomogeneousSections
import AbcDConjecture.Geometry.Plane.Adjunction.LocalResidue
import AbcDConjecture.Geometry.Plane.Adjunction.Monomials
import AbcDConjecture.Geometry.Plane.Adjunction.RegularSections
import AbcDConjecture.Geometry.Plane.Adjunction.Transition
import AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.Volume
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-! # General type from the adjunction frames of a signed surface -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter TopologicalSpace

namespace AbcDConjecture.Plane

open AbcDConjecture.AlgebraicGeometry.Scheme (Raw atGen)

private theorem big_of_independent_monomials {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of K)) (L : X.Modules) (d : ℕ) (hd : 1 ≤ d)
    (hX : topologicalKrullDim X = 2)
    (h : ∀ b : ℕ, 0 < b →
      let M := Vojta.tensorPow L b
      letI := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop).hom
      Module.Finite K Γ(M, ⊤) ∧
        ∃ s : Adjunction.MonomialIndex (b * d) → Γ(M, ⊤), LinearIndependent K s) :
    Vojta.Big π L := by
  refine ⟨2, hX, 2, Eventually.frequently ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with b hb
  let M := Vojta.tensorPow L b
  let := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop).hom
  obtain ⟨hfin, s, hs⟩ := h b hb
  let : Module.Finite K Γ(M, ⊤) := hfin
  have hle : Fintype.card (Adjunction.MonomialIndex (b * d)) ≤
      Vojta.dimensionOfSections π M := hs.fintype_card_le_finrank
  have hb' : b ≤ b * d := by simpa using Nat.mul_le_mul_left b hd
  calc
    b ^ 2 = b * b := pow_two b
    _ ≤ (b * d + 1) * (b * d + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * Fintype.card (Adjunction.MonomialIndex (b * d)) :=
      (Adjunction.two_mul_card_monomialIndex (b * d)).symm
    _ ≤ 2 * Vojta.dimensionOfSections π M := Nat.mul_le_mul_left _ hle

private theorem big_of_surface_chart_frames {K : Type} [Field K] (n : ℕ)
    (hn : 5 ≤ n) (a : Fin 4 → Kˣ) (L : (signedSurface n a).Modules)
    (hdim : topologicalKrullDim (signedSurface n a) = 2)
    (hframes : ∀ (b : ℕ), 0 < b →
      let X := signedSurface n a
      let π := signedSurfaceToSpec n a
      let U := Adjunction.chartOpen n a
      let r := Adjunction.chartCoordinate n a
      let M := Vojta.tensorPow L b
      letI := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop).hom
      Module.Finite K Γ(M, ⊤) ∧ ∃ ω : ∀ i, Γ(M, U i),
        Function.Injective (fun q : Γ(X, U 0) ↦ q • ω 0) ∧
        ∀ i j, M.presheaf.map (Opens.infLERight (U i) (U j)).op (ω j) =
          ((signedSurface n a).presheaf.map (Opens.infLELeft (U i) (U j)).op (r i j)) ^
            (b * (n - 4)) • M.presheaf.map (Opens.infLELeft (U i) (U j)).op (ω i)) :
    Vojta.Big (signedSurfaceToSpec n a) L := by
  refine big_of_independent_monomials _ L (n - 4) (by omega) hdim fun b hb ↦ ?_
  obtain ⟨hfinite, ω, hω, htrans⟩ := hframes b hb
  refine ⟨hfinite, Adjunction.independent_homogeneousSections _ _ (Adjunction.chartOpen n a)
    (Adjunction.chartOpen_cover n a) (Adjunction.chartCoordinate n a)
    (Adjunction.chartCoordinate_self n a 0) _ ω hω ?_
    (Adjunction.chartMonomials_independent n a (by omega) _)⟩
  intro i j
  exact ⟨_, Adjunction.chartCoordinate_overlap n a i j, htrans i j⟩

private theorem pair_of_geometric_resolution {K : Type} [Field K] [CharZero K] (n : ℕ)
    (hn : 0 < n) (a : Fin 4 → Kˣ)
    (h : let a' := fun i ↦ Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom (a i)
         let π := signedSurfaceToSpec n a'
         let D := Scheme.IdealSheafData.vanishingIdeal (.closure (∅ : Set (signedSurface n a')))
         Vojta.HasSimpleNormalCrossings D ∧ Vojta.Big π (Vojta.logCanonicalBundle π D)) :
    Vojta.Pair (signedSurfaceToSpec n a) ∅ := by
  let a' := fun i ↦ Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom (a i)
  let π := signedSurfaceToSpec n a
  let π' := signedSurfaceToSpec n a'
  let ι := Spec.algebraMap K (AlgebraicClosure K)
  obtain ⟨_, _, hc⟩ := surface_charts n hn a
  obtain ⟨⟨g, hg, _⟩, _⟩ := hc (AlgebraicClosure K)
  let f : signedSurface n a' ⟶ pullback π ι := hg.isoPullback.hom
  have hf : f ≫ pullback.snd π ι = π' := hg.isoPullback_hom_snd
  obtain ⟨hs, hp, hi, _⟩ := surface_smooth n hn a'
  have hbir : Vojta.Birat f := by
    refine ⟨_, 𝟙 _, inferInstance, inferInstance, ?_, ?_⟩ <;> rw [Category.id_comp] <;>
      dsimp [f] <;> infer_instance
  refine ⟨signedSurface n a', f, ?_⟩
  change Vojta.Resolution (pullback.snd π ι) (pullback.fst π ι ⁻¹' ∅) f ∧
    Vojta.Big (f ≫ pullback.snd π ι) (Vojta.logK (pullback.snd π ι) (pullback.fst π ι ⁻¹' ∅) f)
  rw [Vojta.Resolution, Vojta.logK, Set.preimage_empty, Set.preimage_empty, hf]
  have hej : IsIntegral (signedSurface n a') :=
    @GeometricallyIntegral.isIntegral_of_subsingleton _ _ π' hi _ _
  exact ⟨⟨hej, hs, hp, hbir, h.1⟩, h.2⟩

/-- The empty-boundary signed hypersurface of degree at least five is of general type
after extension to the algebraic closure. -/
theorem surface_general_type {K : Type}
    [Field K] [CharZero K] (n : ℕ) (hn : 5 ≤ n) (a : Fin 4 → Kˣ) :
    Vojta.Pair (signedSurfaceToSpec n a) ∅ := by
  apply pair_of_geometric_resolution n (by omega) a
  dsimp only
  let a' := fun i ↦ Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom (a i)
  let π := signedSurfaceToSpec n a'
  let X := signedSurface n a'
  let D := Scheme.IdealSheafData.vanishingIdeal (.closure (∅ : Set X))
  obtain ⟨hsm, hp, hi, hdim⟩ := surface_smooth n (by omega : 0 < n) a'
  let : Smooth π := hsm
  let : IsIntegral X := @GeometricallyIntegral.isIntegral_of_subsingleton _ _ π hi _ _
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π := (Vojta.Comparison.projective_iff π).mp hp
  let : Fact (0 < n) := ⟨by omega⟩
  let := (Vojta.Geometry.spFn π).toAlgebra
  have hSNC : Vojta.HasSimpleNormalCrossings D := (Vojta.Geometry.snc_empty π).parameterSNC
  refine ⟨hSNC, ?_⟩
  have hD : Vojta.HasNormalCrossings D := (Vojta.Geometry.nc_empty π).parameterNC
  have hs : (D.support : Set X) = ∅ :=
    (Vojta.Geometry.coe_support_boundaryIdeal ∅).trans closure_empty
  have hM := Vojta.Comparison.represents_logCanonicalBundle π hD
  rw [hs] at hM
  let U := Adjunction.chartOpen n a'
  let η := genericPoint X
  have hη (i : Fin 4) : η ∈ U i := Adjunction.genericPoint_mem_chartOpen n a' i
  obtain ⟨basis, c, _, hframe⟩ := Adjunction.signedSurface_residue_frames n a' (by omega)
  let d₀ := (basis.coord 0).compDer (KaehlerDifferential.D (AlgebraicClosure K) X.functionField)
  let d₁ := (basis.coord 1).compDer (KaehlerDifferential.D (AlgebraicClosure K) X.functionField)
  let g (i : Fin 4) : X.functionField :=
    c * Adjunction.residueEval n a' i (Adjunction.genericCoordinate n a' i) d₀ d₁
  have hlocal (i : Fin 4) (p : X) (hpi : p ∈ U i) :
      ∃ u : (Raw X)ˣ, (Vojta.Geometry.logCanonical π (∅ : Set X)).RegAt p u.val ∧
        atGen X u.val = g i := by
    obtain ⟨u, hu, huη⟩ := hframe i p hpi
    have hg : algebraMap (X.presheaf.stalk p) X.functionField ∘ Adjunction.chartGerm n a' i p hpi =
        Adjunction.genericCoordinate n a' i := by
      funext j
      exact Adjunction.algebraMap_chartCoordinateGerm n a' i p hpi j
    change atGen X u.val = c * Adjunction.residueEval n a' i _ d₀ d₁ at huη
    rw [hg] at huη
    exact ⟨u, hu, huη⟩
  let z (i j : Fin 4) : Γ(X, U i ⊓ U j) :=
    X.presheaf.map (Opens.infLELeft (U i) (U j)).op (Adjunction.chartCoordinate n a' i j)
  have htrans (i j : Fin 4) : g j =
      (X.presheaf.germ (U i ⊓ U j) η ⟨hη i, hη j⟩ (z i j)) ^ (n - 4) * g i := by
    have hz : X.presheaf.germ (U i ⊓ U j) η ⟨hη i, hη j⟩ (z i j) =
        Adjunction.genericCoordinate n a' i j :=
      X.presheaf.germ_res_apply (Opens.infLELeft (U i) (U j)) η ⟨hη i, hη j⟩ _
    rw [hz]
    dsimp only [g]
    rw [Adjunction.residueEval_genericCoordinate_transition n a' (by omega : 4 ≤ n) i j d₀ d₁]
    ac_rfl
  apply big_of_surface_chart_frames n hn a' _ hdim
  intro b _
  obtain ⟨_, ω, _, hω, htransition⟩ :=
    Adjunction.powerSections_of_local_residue hM U hη g hlocal z (n - 4) htrans b
  refine ⟨?_, ω, hω, htransition⟩
  let : IsProper π := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper π
  exact (hM.pow b).finite_sections π

end AbcDConjecture.Plane
