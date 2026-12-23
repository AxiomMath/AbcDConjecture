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
public import Mathlib.AlgebraicGeometry.FunctionField

/-! # Scalars and stalk coordinates for the logarithmic determinant -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbcDConjecture.LogDet

variable {V : Scheme.{0}} {k : Type} [Field k]

/-- The stalk action on the underlying abelian group of a scheme module. -/
scoped instance instStalkModule (M : V.Modules) (p : V) :
    Module (V.presheaf.stalk p) (M.presheaf.stalk p : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := V.presheaf) (M := M.val) p

/-- The algebra on the function field obtained from the structure morphism. -/
abbrev fieldScalars [IsIntegral V] (π : V ⟶ Spec (.of k)) : Algebra k V.functionField :=
  letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra

/-- Scalar restriction on global sections along the structure morphism. -/
abbrev sectionScalars (π : V ⟶ Spec (.of k)) (L : V.Modules) : Module k Γ(L, ⊤) :=
  Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom

/-- Generic value of a global section. -/
abbrev genericValue [IsIntegral V] (L : V.Modules) (s : Γ(L, ⊤)) :=
  L.presheaf.germ ⊤ (genericPoint V) trivial s

/-- Image of a section germ in the generic stalk. -/
abbrev genericOfStalk [IsIntegral V] (L : V.Modules) (p : V) (e : L.presheaf.stalk p) :=
  L.presheaf.stalkSpecializes (genericPoint_specializes p) e

/-- A frame coordinate on the stalk, sending the chosen generator to one. -/
abbrev frameCoord (L : V.Modules) (p : V) :=
  (L.presheaf.stalk p : Type) ≃ₗ[V.presheaf.stalk p] (V.presheaf.stalk p : Type)

/-- The stalk element is represented on a neighborhood by a function invertible off `Δ`. -/
abbrev unitOff (Δ : V.IdealSheafData) (p : V) (z : V.presheaf.stalk p) : Prop :=
  ∃ (U : V.Opens) (hp : p ∈ U) (f : Γ(V, U)), V.presheaf.germ U p hp f = z ∧
    ∀ (y : V) (hy : y ∈ U), y ∉ Δ.support → IsUnit (V.presheaf.germ U y hy f)

end AbcDConjecture.LogDet
