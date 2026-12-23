/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! # Normalized places from stalk valuation rings -/

public section

namespace AbcDConjecture.Plane

open Vojta.Unbounded.Four

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/--
A discrete valuation ring in its fraction field is the ring of regular functions of a place. EOF
-/
lemma exists_place_of_dvr (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A F] [IsFractionRing A F] [Algebra K A] [IsScalarTower K A F] :
    ∃ P : Place K F, ∀ x : F, P.Reg x ↔ x ∈ Set.range (algebraMap A F) := by
  let f := IsScalarTower.toAlgHom K A F
  let e := AlgEquiv.ofInjective f (IsFractionRing.injective A F)
  let : IsDiscreteValuationRing f.range :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  let : IsFractionRing f.range F := IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv (by
    intro x
    change (x : F) = f (e.symm x)
    exact congrArg Subtype.val (e.apply_symm_apply x).symm)
  let v := IsDiscreteValuationRing.maximalIdeal f.range
  refine ⟨FunctionField.atPrime v, fun x ↦ (FunctionField.reg_at v).trans ?_⟩
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact y.property
  · rintro ⟨y, rfl⟩
    exact v.valuation_le_one (e y)

end AbcDConjecture.Plane
