/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import AbcDConjecture.Geometry.Plane.Bigness.BirationalField
import AbcDConjecture.Remarks.Fermat.PlaneMap.FiniteCurve
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionCriteria
import AbcDConjecture.Vojta.KrullDimension
import AbcDConjecture.Vojta.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Composing a finite cover with the resolution of a projective curve -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.Vojta
open AbcDConjecture.Vojta.Geometry (mapFn mapFn_comp)

namespace AbcDConjecture.Remarks.Fermat

/-- A resolution of an integral projective curve is finite and surjective. -/
public theorem finite_surjective_resolution {K : Type} [Field K] {C V : Scheme.{0}}
    [IsIntegral C] (π : C ⟶ Spec (.of K)) (hπ : Projective π) (hd : topologicalKrullDim C = 1)
    (f : V ⟶ C) (hf : Resolution π ∅ f) : IsFinite f ∧ Surjective f := by
  let : IsIntegral V := hf.1
  have : IsProjective π := (Comparison.projective_iff π).mp hπ
  have : IsProper π := IsProjective.isProper π
  have : IsProjective (f ≫ π) := (Comparison.projective_iff _).mp hf.2.2.1
  have : IsProper (f ≫ π) := IsProjective.isProper (f ≫ π)
  have : IsProper f := IsProper.of_comp f π
  have : IsDominant f := hf.2.2.2.1.isDominant
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (f ≫ π)
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
  have : IsNoetherian V := ⟨⟩
  let : Nontrivial C := (nontrivial_iff_topologicalKrullDim_pos C).2 (by rw [hd]; decide)
  have hdV := (Plane.resolution_krullDim_eq π hπ f hf).trans hd
  exact finite_surjective_of_proper_dominant_curve f hdV.le

/-- A birational change of the source preserves the extension degree of the morphism,
computed using the actual maps of generic stalks. -/
public theorem finrank_comp_birat {V C D : Scheme.{0}} [IsIntegral V] [IsIntegral C] [IsIntegral D]
    (f : V ⟶ C) (hf : Birat f) (p : C ⟶ D) [IsDominant p] :
    letI := hf.isDominant
    letI := (mapFn p).hom.toAlgebra
    letI := (mapFn (f ≫ p)).hom.toAlgebra
    Module.finrank D.functionField V.functionField =
      Module.finrank D.functionField C.functionField := by
  let := hf.isDominant
  let := (mapFn p).hom.toAlgebra
  let := (mapFn (f ≫ p)).hom.toAlgebra
  let e := RingEquiv.ofBijective (mapFn f).hom hf.bijective_mapFn
  symm
  apply Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl _) e
  ext x
  exact ConcreteCategory.congr_hom (mapFn_comp f p) x

end AbcDConjecture.Remarks.Fermat
