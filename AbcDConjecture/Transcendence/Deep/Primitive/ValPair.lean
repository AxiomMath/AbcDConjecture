/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! # Cancellation for locally finitely presented morphisms of schemes
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Cancel a locally finite type morphism from a locally finitely presented composite. -/
lemma LocallyOfFinitePresentation.of_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hfg : LocallyOfFinitePresentation (f ≫ g)] [hg : LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  wlog h : IsAffine Z generalizing X Y Z
  · have hPres : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation)
    have hType : IsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType)
    apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
        _ (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))).mpr
    intro U
    have H := IsZariskiLocalAtTarget.restrict (P := @LocallyOfFinitePresentation) hfg U.1
    rw [morphismRestrict_comp] at H
    exact @this _ _ _ _ _ H
      (IsZariskiLocalAtTarget.restrict (P := @LocallyOfFiniteType) hg U.1)
      inferInstance
  constructor
  intro U hU V hV e
  have hZ : IsAffineOpen (⊤ : Z.Opens) := isAffineOpen_top _
  apply RingHom.FinitePresentation.of_comp_finiteType (g.appLE ⊤ U le_top).hom
  · erw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    exact LocallyOfFinitePresentation.finitePresentation_appLE _ hZ hV _
  · exact LocallyOfFiniteType.finiteType_appLE _ hZ hU _

end AlgebraicGeometry
