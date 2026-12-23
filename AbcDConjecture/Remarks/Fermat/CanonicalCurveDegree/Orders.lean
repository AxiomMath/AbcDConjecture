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
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Geometry.LogDet.CanonicalDegree
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Geometry.Plane.Bigness.CanonicalDegree
import AbcDConjecture.Geometry.Plane.Places.DifferentialOrder
import AbcDConjecture.Geometry.Plane.SmoothPlaces
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorTheory

/-! # The degree and local orders of a rational canonical divisor -/

public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Remarks.Fermat

universe u v

/-- On a curve function field there is a nonzero differential `dt` whose divisor has degree
`2g - 2`. Its coefficient at each place is the order of the scalar expressing `dt` in the
basis given by the differential of any uniformizer at that place. -/
theorem exists_canonical_divisor_degree {k : Type u} {F : Type v} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] :
    ∃ (t : F) (C : Divisor k F), Nonconstant k t ∧ KaehlerDifferential.D k F t ≠ 0 ∧
      deg C = 2 * (genus k F : ℤ) - 2 ∧
      ∀ (P : Place k F) (z : F), P.ord z = 1 →
        ∃ b : F, b ≠ 0 ∧ KaehlerDifferential.D k F t = b • KaehlerDifferential.D k F z ∧
          P.ord b = C P := by
  let : FunctionFieldTheory.{u, v} k := functionFieldTheory k
  obtain ⟨t, C, ht, hupper, hC⟩ := LogDet.exists_canonical_divisor k F
  have hnc := nonconstant_iff_transcendental.mpr ht
  obtain ⟨B, hB, hlower⟩ := Plane.exists_differentialDivisor hnc
  have hlocal (P : Place k F) (z : F) (hz : P.ord z = 1) :
      ∃ b : F, b ≠ 0 ∧ KaehlerDifferential.D k F t = b • KaehlerDifferential.D k F z ∧
        P.ord b = C P ∧ P.ord b = B P := by
    obtain ⟨δ, hδ, _, _, _⟩ := LogDet.exists_uniformizer_derivation P z hz
    obtain ⟨b, hb, horder⟩ := Plane.differential_order_at_place t hnc P z hz
    have he : δ t = b := by
      have h := congrArg (fun w ↦ δ.liftKaehlerDifferential w) hb
      simpa only [map_smul, Derivation.liftKaehlerDifferential_comp_D, hδ, smul_eq_mul,
        mul_one] using h
    subst b
    obtain ⟨hδt, hδord⟩ := hC P z hz δ hδ
    exact ⟨δ t, hδt, hb, hδord, horder.trans (hB P).symm⟩
  have heq : C = B := by
    ext P
    obtain ⟨z, hz⟩ := P.exists_ord_one
    obtain ⟨_, _, _, hc, hb⟩ := hlocal P z hz
    exact hc.symm.trans hb
  have hdt : KaehlerDifferential.D k F t ≠ 0 := by
    obtain ⟨δ, hδ, _⟩ := LogDet.exists_parameter_derivation hnc
    intro h
    have he := congrArg (fun w ↦ δ.liftKaehlerDifferential w) h
    rw [Derivation.liftKaehlerDifferential_comp_D, hδ, map_zero] at he
    exact one_ne_zero he
  refine ⟨t, C, hnc, hdt, le_antisymm hupper (by rwa [heq]), fun P z hz ↦ ?_⟩
  obtain ⟨b, hb₀, hb, hc, _⟩ := hlocal P z hz
  exact ⟨b, hb₀, hb, hc⟩

end AbcDConjecture.Remarks.Fermat
