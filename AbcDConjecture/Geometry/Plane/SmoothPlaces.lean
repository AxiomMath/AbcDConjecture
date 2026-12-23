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
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Geometry.Plane.Places.Center
import AbcDConjecture.Geometry.Plane.Places.DifferentialOrder
import AbcDConjecture.Geometry.Plane.Places.FieldOne
import AbcDConjecture.Geometry.Plane.Places.LocalDVR
import AbcDConjecture.Geometry.Plane.Places.Projective

/-! # The orders of rational differentials on a smooth projective curve -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

/-- The local rings of the closed points give exactly the normalized places. Relative to a
uniformizer, the coefficient of `dt` has order `e - 1` on a finite fibre and `-e - 1` at a pole. -/
theorem smooth_curve_places {K : Type} [Field K]
    [CharZero K] [IsAlgClosed K] {V : Scheme.{0}} [IsIntegral V] (π : V ⟶ Spec (.of K))
    [Smooth π] (hproj : Vojta.Projective π) (hdim : topologicalKrullDim V = 1) :
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
    let F : Type := V.functionField
    IsCurve K F ∧
      (∃ e : {p : V // IsClosed ({p} : Set V)} ≃ Place K F,
        ∀ p (x : F), (e p).Reg x ↔ x ∈ Set.range (algebraMap (V.presheaf.stalk p.1) F)) ∧
      ∀ (t : F), Nonconstant K t → ∀ (P : Place K F) (z : F), P.ord z = 1 →
        ∃ b : F, KaehlerDifferential.D K F t = b • KaehlerDifferential.D K F z ∧
          P.ord b = (P.value t).elim (P.ord t - 1)
            (fun a ↦ P.ord (t - algebraMap K F a) - 1) := by
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let : Algebra K V.functionField :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
  let : IsProper π := isProper_of_vojta_projective hproj
  let hcurve : IsCurve K V.functionField := isCurve_of_locallyOfFiniteType_dim_one π hdim
  exact ⟨hcurve, closed_points_equiv_places π hdim (curve_closed_stalk_dvr π hdim),
    fun t ht P z hz ↦ differential_order_at_place t ht P z hz⟩

end AbcDConjecture.Plane
