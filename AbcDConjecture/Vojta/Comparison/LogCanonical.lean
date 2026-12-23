/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.CartierLine
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
import AbcDConjecture.Vojta.Comparison.Variety
import AbcDConjecture.Vojta.Geometry.Comparison.LogCanonical
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalRealization
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.BundleCriterion
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings

/-! # The chosen log canonical bundle

For a smooth integral variety over a perfect field and a normal crossings ideal, the chosen log
canonical sheaf is isomorphic to the realization of the framed log canonical line.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ Spec (.of k)}
variable {M : X.Modules} {D : X.IdealSheafData}

/-- The framed description recognizes all witnesses of the sheaf-theoretic log canonical
bundle predicate, not just the selected one. -/
public theorem logCanonical_iff [PerfectField k] [IsIntegral X] [Smooth π]
    (h : HasNormalCrossings D) :
    IsLogCanonicalBundle π D M ↔ Represents (Geometry.logCanonical π D.support) M := by
  have actual := Geometry.logCanonical_realization π (h.nc π)
  have witness : IsLogCanonicalBundle π D (Geometry.Bridge.sheaf
      (Geometry.logCanonical π D.support)) :=
    (congrArg (fun I => IsLogCanonicalBundle π I _) (h.eq π)).mpr actual
  refine ⟨fun hw => Geometry.logCanonical_unique hw witness, ?_⟩
  rintro ⟨i⟩
  obtain ⟨K, B, hK, hB, ⟨t⟩⟩ := witness
  exact ⟨K, B, hK, hB, ⟨i ≪≫ t⟩⟩

/-- The chosen log canonical bundle is represented by the geometric log canonical line for the same
normal crossings ideal. -/
public theorem represents_logCanonicalBundle [PerfectField k] [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    Represents (Geometry.logCanonical π D.support) (logCanonicalBundle π D) := by
  obtain ⟨i⟩ := Geometry.logCanonical_chosen
    ((logCanonical_iff (π := π) h).mpr (represents_sheaf _))
  exact ⟨i.symm⟩

/-- For a closed boundary, the `logK` occurring in the slope samples is presented by the
log canonical line of the reduced inverse image on the given resolution. -/
public theorem represents_logK [PerfectField k] {V : Scheme.{0}} {B : Set X} (hb : IsClosed B)
    {f : V ⟶ X} (hf : Resolution π B f) :
    Represents (Geometry.logCanonical (f ≫ π) (f ⁻¹' B)) (logK π B f) := by
  have := hf.1
  have := hf.2.1
  let I : V.IdealSheafData := .vanishingIdeal (.closure (f ⁻¹' B))
  have hI : HasNormalCrossings I := normalCrossings_of_simple hf.2.2.2.2
  have hs : (I.support : Set V) = f ⁻¹' B :=
    (Geometry.coe_support_boundaryIdeal _).trans (hb.preimage f.continuous).closure_eq
  exact hs ▸ represents_logCanonicalBundle (f ≫ π) hI

/-- Reducedness, Cartierity and recovery of the ideal from its support, as required by
`LogFacts.divisor`. -/
public theorem divisor_of_normalCrossings [PerfectField k] (π : X ⟶ Spec (.of k)) [Smooth π]
    {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧
      D = .vanishingIdeal (.closure (D.support : Set X)) := by
  have he := h.eq π
  have d := Geometry.BoundaryProperties.divisor_of_nc (h.nc π)
  exact ⟨(congrArg (fun I : X.IdealSheafData => IsReduced I.subscheme) he).mpr d.2.1,
    (congrArg IsEffectiveCartier he).mpr (effectiveCartier_of_lineOf d.2.2), he⟩

/-- With empty boundary, the chosen log canonical sheaf is isomorphic to any canonical
sheaf. -/
public theorem empty_log [PerfectField k] [IsIntegral X] (π : X ⟶ Spec (.of k)) [Smooth π]
    {M : X.Modules} (h : Canonical π M) :
    Nonempty (logCanonicalBundle π (.vanishingIdeal (.closure ∅)) ≅ M) := by
  let D : X.IdealSheafData := .vanishingIdeal (.closure ∅)
  have hD : HasNormalCrossings D := (Geometry.nc_empty π).parameterNC
  have r := represents_logCanonicalBundle π hD
  have hs : (D.support : Set X) = ∅ := (Geometry.coe_support_boundaryIdeal _).trans closure_empty
  rw [hs] at r
  have i := (AbcDConjecture.Transcendence.LineBundle.Isomorphic.refl (Geometry.canonical π)).mul
    (Geometry.boundaryLine_empty (X := X))
  rw [mul_one] at i
  obtain ⟨e⟩ := r.congr i
  obtain ⟨j⟩ := canonical_unique (Geometry.BoundaryProperties.isCanonical π) h
  exact ⟨e ≪≫ j⟩

end AbcDConjecture.Vojta.Comparison
