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
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.DenseOpen.Positivity
public import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.LogGeneralType
public import AbcDConjecture.Vojta.Geometry.Exceptional.Properties
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Scheme
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.BaseChange
import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.UniformSlope
import AbcDConjecture.Vojta.Geometry.Exceptional.ResolutionIndependence
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Topology.Sober

/-!
# The exceptional locus theorem

The uniform slope over algebraically closed fields descends by base change
of the line bundles and of Q-effectivity.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap comp_lineMap)
open AbcDConjecture.Transcendence.LineBundle (IsAmple)

namespace AbcDConjecture.Vojta.Geometry

attribute [local instance low] IsProjective.isProper

namespace Exceptional

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
  {π : X ⟶ Sp k} [IsProjective π] {D : Set X}
  (canon : CanonicalSpec) (lcd : DenseOpen.DenseOpenTheorem)
include canon lcd

/-- A uniform divisor bound for tests not contained in the exceptional locus. -/
lemma bound (hD : IsClosed D) {H : Line X} (hH : H.IsAmple) :
    ∃ n : ℕ, 0 < n ∧
      ∀ {Y : Scheme} (f : Y ⟶ X) [IsProjective (f ≫ π)]
        [GeometricallyIntegral (f ≫ π)] [Nontrivial Y],
        SNC (f ≫ π) (f ⁻¹' D) → Big (lineMap f H) →
        f ⁻¹' exceptional π D ≠ Set.univ →
        QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / lineMap f H) := by
  let p := geomProj π
  have h : IsPullback p (geomπ π) π (geomBase k) := .of_hasPullback _ _
  have : IsAffineHom p := MorphismProperty.of_isPullback h.flip inferInstance
  obtain ⟨hc, n, hn, b⟩ := maximal (π := geomπ π) canon (lcd _) (hD.preimage p.continuous)
    (hH.pull_affine p)
  refine ⟨n, hn, ?_⟩
  intro Y f _ _ _ hs hb hg
  have := GeometricallyIntegral.isIntegral_of_subsingleton (f ≫ π)
  have := hs.smooth
  let q := pullback.fst f p
  let g := pullback.snd f p
  have h₁ : IsPullback q g f p := .of_hasPullback _ _
  have h₂ := h₁.paste_vert h
  have : IsProjective (g ≫ geomπ π) := IsProjective.of_isPullback h₂ inferInstance
  have : IsAffineHom q := MorphismProperty.of_isPullback h₁.flip inferInstance
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ h₂
  have := q.surjective.nontrivial
  apply (canon.qEff_baseChange hs.nc h₂ n _).mp
  have ed : g ⁻¹' (p ⁻¹' D) = q ⁻¹' (f ⁻¹' D) := by
    change (g ≫ p) ⁻¹' D = (q ≫ f) ⁻¹' D
    rw [h₁.w]
  have el : lineMap g (lineMap p H) = lineMap q (lineMap f H) := by
    simpa only [comp_lineMap, MonoidHom.comp_apply] using
      congrArg (fun i ↦ lineMap i H) h₁.w.symm
  rw [← ed, ← el]
  refine b _ ?_ g (ed.symm ▸ hs.baseChange h₂)
    (el.symm ▸ hb.pull_affine q) rfl
  intro he
  obtain ⟨y, hy⟩ := Set.nonempty_compl.mpr hg
  obtain ⟨z, rfl⟩ := q.surjective y
  apply hy
  change (q ≫ f) z ∈ exceptional π D
  rw [h₁.w]
  exact ⟨g z, ((genericPoint_specializes z).map g.continuous).mem_closed hc he, rfl⟩

/-- Collect the geometric properties of the exceptional locus for a log-general-type pair. -/
lemma properties (hD : IsClosed D) (hD' : D ≠ Set.univ) (hl : GeomLogGeneral π D) :
    ExceptionalProperties π D where
  closed := exceptional_closed canon lcd hD
  ne_univ := exceptional_ne_univ canon lcd hD hD' hl
  subset := by
    intro x hx
    obtain ⟨y, rfl⟩ := (geomProj π).surjective x
    exact ⟨y, .inl hx, rfl⟩
  baseChange h := exceptional_baseChange canon lcd hD h
  baseChange_algClosed h := exceptional_baseChange_algClosed canon lcd hD h
  eq_badUnion := exceptional_baseChange_algClosed canon lcd hD
    (show IsPullback (𝟙 X) π π (𝟙 _) from .of_id_fst)
  slope hH := bound canon lcd hD hH

end Exceptional

/-- Canonical comparison and the dense-open bound imply the geometric exceptional locus theorem. -/
theorem exceptionalLocusTheorem (canon : CanonicalSpec) (lcd : DenseOpen.DenseOpenTheorem) :
    ExceptionalLocusTheorem := by
  intro k _ _ X π _ _ D hD hD'
  refine ⟨canon.geom_iff hD hD',
    fun h ↦ ((canon.geom_iff hD hD').trans (canon.logGeneral_iff h)).symm, ?_,
    Exceptional.properties canon lcd hD hD'⟩
  intro K _ Y p q i h
  have := CanonicalSpec.charZero i
  have : IsProper p := MorphismProperty.of_isPullback h inferInstance
  have : GeometricallyIntegral p := MorphismProperty.of_isPullback h inferInstance
  have : Surjective q := MorphismProperty.of_isPullback h.flip inferInstance
  have hq : q ⁻¹' D ≠ Set.univ := fun e ↦ hD' (q.surjective.preimage_injective e)
  rw [canon.geom_iff hD hD', canon.geom_iff (hD.preimage q.continuous) hq]
  exact canon.logGeneral_baseChange hD hD' h

end AbcDConjecture.Vojta.Geometry
