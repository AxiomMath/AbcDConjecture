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
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionCriteria
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Equivalence
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount

/-! # Transport of the coordinate divisor to a birational model -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Vojta.Geometry
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks.Fermat

/-- A birational morphism identifies the two function fields over the base and induces this
same identification on the morphisms from their generic points. -/
public theorem exists_fieldEquiv_of_birat {K : Type} [Field K] {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] (π : Y ⟶ Spec (.of K)) {f : X ⟶ Y} (hf : Vojta.Birat f) :
    letI := LogDet.fieldScalars π
    letI := LogDet.fieldScalars (f ≫ π)
    ∃ e : (Y.functionField : Type) ≃ₐ[K] (X.functionField : Type),
      X.fromSpecStalk (genericPoint X) ≫ f =
        Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Y.fromSpecStalk (genericPoint Y) := by
  have := hf.isDominant
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := LogDet.fieldScalars π
  let := LogDet.fieldScalars (f ≫ π)
  let g : (Y.functionField : Type) →ₐ[K] (X.functionField : Type) :=
    { (mapFn f).hom with
      commutes' := fun c ↦ by
        change mapFn f (((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫
          Y.germToFunctionField ⊤).hom c) =
          ((Scheme.ΓSpecIso (.of K)).inv ≫ (f ≫ π).appTop ≫ X.germToFunctionField ⊤).hom c
        simpa only [spFn_eq] using (spFn_comp f π c).symm }
  exact ⟨AlgEquiv.ofBijective g hf.bijective_mapFn, ptFn_comp f⟩

/-- Replacing a curve function field by an isomorphic model does not change the degree of
the coordinate divisor. This includes tuples with identically vanishing coordinates. -/
public theorem lineDegree_equiv {K F G ι : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Field G] [Algebra K F] [Algebra K G] [IsCurve K F] [IsCurve K G]
    [Finite ι] [Nonempty ι] (e : F ≃ₐ[K] G) (x : ι → F) :
    deg (lineDiv K (e ∘ x)) = deg (lineDiv K x) := by
  let := FunctionField.divisorTheory (k := K)
  suffices he : lineDiv K (e ∘ x) = divisorEquiv e (lineDiv K x) by rw [he, deg_divisorEquiv]
  ext P
  rw [divisorEquiv_apply]
  obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv (e ∘ x) P
  obtain ⟨j, hj⟩ := exists_neg_ord_eq_lineDiv x (placeEquiv e P)
  exact le_antisymm (hi ▸ neg_ord_le_lineDiv x (placeEquiv e P) i)
    (hj ▸ neg_ord_le_lineDiv (e ∘ x) P j)

end AbcDConjecture.Remarks.Fermat
