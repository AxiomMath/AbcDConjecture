/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The minimal field of definition of a point

The residue-field homomorphism of a field-valued scheme point identifies its minimal field
of definition as a subfield of the value field. For an algebraic point on a separated scheme
locally of finite type over the ground field, that subfield is a finite extension.

`Scheme.SpecToEquivOfField` identifies field-valued points with scheme points equipped with
residue-field embeddings.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
variable {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}

namespace Point

private abbrev data (x : Pt π Ω) := Scheme.SpecToEquivOfField Ω X x.val

private def baseMap (p : X) := Spec.preimage (X.fromSpecResidueField p ≫ π)

private theorem over (x : Pt π Ω) :
    baseMap (π := π) (data x).1 ≫ (data x).2 = CommRingCat.ofHom (algebraMap k Ω) := by
  apply Spec.map_injective
  rw [Spec.map_comp, baseMap, Spec.map_preimage, ← Category.assoc]
  exact (congrArg (· ≫ π) ((Scheme.SpecToEquivOfField Ω X).symm_apply_apply x.val)).trans x.property

/-- The image in the value field of the residue field at the support of `x`. -/
def field (x : Pt π Ω) : IntermediateField k Ω :=
  (data x).2.hom.fieldRange.toIntermediateField fun a =>
    ⟨baseMap (π := π) (data x).1 a, DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (over x)) a⟩

private def factor (x : Pt π Ω) (E : IntermediateField k Ω) (h : field x ≤ E) :
    X.residueField (data x).1 ⟶ CommRingCat.of E :=
  CommRingCat.ofHom ((data x).2.hom.codRestrict E fun a => h (show _ ∈ field x from ⟨a, rfl⟩))

private def pointOver (x : Pt π Ω) (E : IntermediateField k Ω) (h : field x ≤ E) : Pt π E := by
  refine ⟨Spec.map (factor x E h) ≫ X.fromSpecResidueField (data x).1, ?_⟩
  rw [Category.assoc, ← Spec.map_preimage (X.fromSpecResidueField _ ≫ π), ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (over x)) a

private theorem extends_pointOver (x : Pt π Ω) (E : IntermediateField k Ω) (h : field x ≤ E) :
    Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ (pointOver x E h).val = x.val := by
  change _ ≫ Spec.map _ ≫ _ = _
  rw [← Category.assoc, ← Spec.map_comp]
  exact (Scheme.SpecToEquivOfField Ω X).symm_apply_apply x.val

/-- An intermediate field admits a lift of the point exactly when it contains its residue image. -/
theorem defined_iff (x : Pt π Ω) (E : IntermediateField k Ω) :
    (∃ y : Pt π E, Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ y.val = x.val) ↔
      field x ≤ E := by
  constructor
  · rintro ⟨y, hy⟩
    let z := data y
    let w : (p : X) × (X.residueField p ⟶ CommRingCat.of Ω) :=
      ⟨z.1, z.2 ≫ CommRingCat.ofHom E.val.toRingHom⟩
    have hw : (Scheme.SpecToEquivOfField Ω X).symm w = x.val := by
      rw [Scheme.SpecToEquivOfField_symm_apply]
      change Spec.map (_ ≫ _) ≫ _ = _
      rw [Spec.map_comp, Category.assoc]
      exact (congrArg (Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ ·)
        ((Scheme.SpecToEquivOfField E X).symm_apply_apply y.val)).trans hy
    have he : w = data x := (Scheme.SpecToEquivOfField Ω X).symm.injective
      (hw.trans ((Scheme.SpecToEquivOfField Ω X).symm_apply_apply x.val).symm)
    change (data x).2.hom.fieldRange ≤ E.toSubfield
    rw [← he]
    rintro _ ⟨a, rfl⟩
    exact (z.2 a).property
  · intro h
    exact ⟨pointOver x E h, extends_pointOver x E h⟩

/-- The canonical lift of `x` to its field of definition. -/
def desc (x : Pt π Ω) : Pt π (field x) := pointOver x (field x) le_rfl

/-- Extending scalars on the canonical lift gives the original point. -/
theorem extends_desc (x : Pt π Ω) :
    Spec.map (CommRingCat.ofHom (field x).val.toRingHom) ≫ (desc x).val = x.val :=
  extends_pointOver x (field x) le_rfl

instance (x : Pt π Ω) : IsPreimmersion (desc x).val := by
  have : IsClosedImmersion (Spec.map (factor x (field x) le_rfl)) :=
    IsClosedImmersion.spec_of_surjective _ (by rintro ⟨a, b, rfl⟩; exact ⟨b, rfl⟩)
  change IsPreimmersion (Spec.map (factor x (field x) le_rfl) ≫ _)
  infer_instance

/-- An algebraic point of a separated scheme locally of finite type has finite degree. -/
instance (x : Pt π Ω) [Algebra.IsAlgebraic k Ω] [IsSeparated π] [LocallyOfFiniteType π] :
    Module.Finite k (field x) := by
  have hi : IsIntegralHom ((desc x).val ≫ π) := by
    rw [(desc x).property]
    exact IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have := IsIntegralHom.of_comp (desc x).val π
  have : IsClosedImmersion (desc x).val :=
    .of_isPreimmersion _ (desc x).val.isClosedMap.isClosed_range
  have hf : IsFinite ((desc x).val ≫ π) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨hi, inferInstance⟩
  rw [(desc x).property] at hf
  exact RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hf)

/-- The field and descent data of an algebraic point in minimal descent, with the relative degree
equal to the ratio of the two absolute degrees. -/
def fieldOfDefinition [NumberField k] [IsSeparated π] [LocallyOfFiniteType π] (x : AlgPt π) :
    FieldOfDefinition x where
  F := field x
  num := NumberField.of_module_finite k _
  finite := inferInstance
  desc := desc x
  extends_eq := extends_desc x
  minimal E y h := (defined_iff x E).mp ⟨y, h⟩

end Point

end AbcDConjecture.Vojta.Geometry
