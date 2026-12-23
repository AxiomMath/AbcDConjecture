/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Finite generation and valuative extensions of the generic point
-/

public section

open CategoryTheory AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry

variable {A : Type} [CommRing A] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (.of A))

/-- The function field of an integral scheme locally of finite presentation over an affine base
is essentially of finite type over the base ring. -/
theorem essFiniteType_spFn [LocallyOfFinitePresentation π] :
    letI := (spFn π).toAlgebra
    Algebra.EssFiniteType A X.functionField := by
  change (spFn π).EssFiniteType
  let x := genericPoint X
  change (Spec.preimage (X.fromSpecStalk x ≫ π)).hom.EssFiniteType
  have hs : Spec.preimage ((Spec (.of A)).fromSpecStalk (π x)) =
      StructureSheaf.toStalk A (π x) :=
    (congrArg Spec.preimage (Spec.fromSpecStalk_eq' (.of A) (π x))).trans (Spec.preimage_map _)
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk π, Spec.preimage_comp, Spec.preimage_map, hs]
  change (((π.stalkMap x).hom).comp (StructureSheaf.toStalk A (π x)).hom).EssFiniteType
  refine RingHom.EssFiniteType.comp ?_ (LocallyOfFiniteType.stalkMap π x)
  let p : PrimeSpectrum A := π x
  have := p.isPrime
  exact RingHom.essFiniteType_algebraMap.mpr
    (Algebra.EssFiniteType.of_isLocalization ((structurePresheafInCommRingCat A).stalk p)
      p.asIdeal.primeCompl)

/-- On a proper scheme, the generic point extends to any valuation ring of the function field
that contains the image of the base ring. -/
theorem extends_ptFn [hp : IsProper π] (V : ValuationSubring X.functionField)
    (h : ∀ a, spFn π a ∈ V) :
    ∃ x : Spec (.of V) ⟶ X, Spec.algebraMap V X.functionField ≫ x =
      X.fromSpecStalk (genericPoint X) := by
  let s : ValuativeCommSq π := {
    R := V
    K := X.functionField
    i₁ := X.fromSpecStalk (genericPoint X)
    i₂ := Spec.map (CommRingCat.ofHom ((spFn π).codRestrict V h))
    commSq := ⟨by
      rw [← Spec.map_comp]
      exact (Spec.map_preimage _).symm⟩ }
  rw [IsProper.eq_valuativeCriterion] at hp
  obtain ⟨u⟩ := hp.1.1.1 s
  exact ⟨u.default.l, u.default.fac_left⟩

end AbcDConjecture.Vojta.Geometry
