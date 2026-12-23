/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Geometry.Plane.Bigness.Dimension
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Set.Image
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-! # The function field of a birational resolution -/

public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbcDConjecture.Plane

/-- Pullback along a resolution identifies the generic stalks as algebras over the base field. -/
theorem resolution_functionField_equiv {k : Type} [Field k] {V Y : Scheme.{0}}
    [IsIntegral V] [IsIntegral Y] (π : V ⟶ Spec (.of k)) (f : Y ⟶ V)
    (hres : Vojta.Resolution π ∅ f) :
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    letI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ π).appTop ≫
      Y.germToFunctionField ⊤).hom.toAlgebra
    Nonempty ((V.functionField : Type) ≃ₐ[k] (Y.functionField : Type)) := by
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  let aV := (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤
  let aY := (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ π).appTop ≫ Y.germToFunctionField ⊤
  let := aV.hom.toAlgebra
  let := aY.hom.toAlgebra
  obtain ⟨U, i, hi, hdi, hif, hdif⟩ := hres.2.2.2.1
  let : IsOpenImmersion i := hi
  let : IsOpenImmersion (i ≫ f) := hif
  let : IsDominant (i ≫ f) := hdif
  let : IsDominant f := IsDominant.of_comp i f
  let : Nonempty U := hdi.denseRange.nonempty
  let : IsIntegral U := isIntegral_of_isOpenImmersion i
  have hgen : IsGenericPoint (f (genericPoint Y)) Set.univ := by
    simpa only [Set.image_univ, f.denseRange.closure_range] using
      (genericPoint_spec Y).image f.continuous
  let e := V.presheaf.stalkCongr ((genericPoint_spec V).inseparable hgen)
  let φ : V.functionField ⟶ Y.functionField := e.hom ≫ f.stalkMap (genericPoint Y)
  have hstalk : IsIso (f.stalkMap (genericPoint Y)) := by
    rw [← genericPoint_eq_of_isOpenImmersion i]
    have hcomp : IsIso ((i ≫ f).stalkMap (genericPoint U)) := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at hcomp
    exact (isIso_comp_right_iff _ (i.stalkMap (genericPoint U))).mp hcomp
  have hφ : IsIso φ := by
    dsimp only [φ]
    infer_instance
  have hcomm : V.germToFunctionField ⊤ ≫ φ = f.appTop ≫ Y.germToFunctionField ⊤ :=
    (V.presheaf.germ_stalkSpecializes_assoc (Opens.mem_top (genericPoint V))
      (hgen.specializes (Set.mem_univ _)) (f.stalkMap (genericPoint Y))).trans
      (f.germ_stalkMap ⊤ (genericPoint Y) (Opens.mem_top _))
  have halg : aV ≫ φ = aY := by
    simp only [aV, aY, Category.assoc, hcomm, Scheme.Hom.comp_appTop]
  refine ⟨{ (asIso φ).commRingCatIsoToRingEquiv with commutes' := ?_ }⟩
  intro c
  change (aV ≫ φ) c = aY c
  rw [halg]

/-- An integral projective scheme and its resolution have the same Krull dimension. -/
theorem resolution_krullDim_eq {k : Type} [Field k] {V Y : Scheme.{0}}
    [IsIntegral V] [IsIntegral Y] (π : V ⟶ Spec (.of k)) (hp : Vojta.Projective π)
    (f : Y ⟶ V) (hres : Vojta.Resolution π ∅ f) :
    topologicalKrullDim Y = topologicalKrullDim V := by
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π := ⟨hp⟩
  let := AbcDConjecture.AlgebraicGeometry.IsProjective.isQuasiProjective π
  let := AbcDConjecture.AlgebraicGeometry.IsQuasiProjective.locallyOfFiniteType π
  let : Smooth (f ≫ π) := hres.2.1
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ π).appTop ≫ Y.germToFunctionField ⊤).hom.toAlgebra
  obtain ⟨e⟩ := resolution_functionField_equiv π f hres
  rw [curveModel_dim_eq_trdeg (f ≫ π), curveModel_dim_eq_trdeg π, e.trdeg_eq]

end AbcDConjecture.Plane
