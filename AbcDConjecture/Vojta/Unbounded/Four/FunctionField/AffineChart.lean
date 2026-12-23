/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Affine charts

The affine chart is the normalization of the affine line in the curve function field.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

namespace FunctionField

universe u v

variable {k : Type u} [Field k]

open Polynomial Module
open scoped IntermediateField

variable {F : Type v} [Field F] [Algebra k F]

/-- Some desired properties of an affine chart (additional
hypotheses such as Dedekind are generally used with this). -/
structure Chart (x : F) (A : Subalgebra k F) : Prop where
  mem : x ∈ A
  not_field : ¬ IsField A
  integral {S : Subalgebra k F} : x ∈ S → ∀ {y}, y ∈ A → IsIntegral S y

variable {x : F} {A : Subalgebra k F}

/-- An affine chart lies in each place ring regular on its parameter. -/
theorem Chart.le_O (ha : Chart x A) {P : Place k F} (hx : P.Reg x) : A ≤ P.O :=
  fun _ h ↦ P.reg_of_isIntegral le_rfl (ha.integral hx h)

/-- Any valuation ring over the ground field containing the parameter contains the chart. -/
theorem Chart.le_val (ha : Chart x A) {V : ValuationSubring F}
    (h : ∀ a : k, algebraMap k F a ∈ V) (hx : x ∈ V) : A.toSubring ≤ V.toSubring := by
  let S : Subalgebra k F := { V.toSubring with algebraMap_mem' := h }
  intro y hy
  have hy' : IsIntegral V y := ha.integral (S := S) hx hy
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
  exact z.property

private theorem int_transfer {S : Subalgebra k F} (hx : x ∈ S) {y}
    (hy : (aeval (R := k) x).toRingHom.IsIntegralElem y) :
    IsIntegral S y := by
  let f := (aeval (R := k) x).codRestrict S fun _ ↦
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) (aeval_mem_adjoin_singleton k x)
  exact RingHom.IsIntegralElem.of_comp (f := f.toRingHom) hy

private theorem rat_alg [IsAlgClosed k] [IsCurve k F] (hx : Nonconstant k x)
    [Algebra k[X] F]
    (h : ∀ p : k[X], algebraMap k[X] F p = aeval x p) :
    ∃ _ : Algebra (RatFunc k) F,
      IsScalarTower k[X] (RatFunc k) F ∧ FunctionField k F ∧
      finrank (RatFunc k) F = finrank k⟮x⟯ F := by
  let e := RatFunc.algEquivOfTranscendental x hx.transcendental
  let f := k⟮x⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have he : finrank (RatFunc k) F = finrank k⟮x⟯ F :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
  have hfin : FunctionField k F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr hx.finite)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  refine ⟨_, .of_algebraMap_eq ?_, hfin, he⟩
  intro p
  rw [h]
  change _ = k⟮x⟯.val (e (algebraMap _ _ p))
  unfold e
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algHom_apply]
  rfl

/-- A nonconstant parameter has an affine normalization finite over the polynomial ring. -/
theorem chart_full [CharZero k] [IsAlgClosed k] [IsCurve k F] (hx : Nonconstant k x) :
    ∃ (_ : Algebra k[X] F) (_ : Algebra (RatFunc k) F),
      IsScalarTower k[X] (RatFunc k) F ∧
      finrank (RatFunc k) F = finrank k⟮x⟯ F ∧
      ∃ (A : Subalgebra k F) (_ : Algebra k[X] A),
        IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType k A ∧ Chart x A ∧
        IsScalarTower k[X] A F ∧ IsScalarTower k k[X] A ∧ Module.Finite k[X] A ∧
        (algebraMap k[X] A X : F) = x := by
  let := (aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k k[X] F :=
    .of_algebraMap_eq fun _ ↦ ((aeval x).commutes _).symm
  obtain ⟨_, tw, hfin, he⟩ := rat_alg hx (fun _ ↦ rfl)
  refine ⟨_, _, tw, he, ?_⟩
  let B := FunctionField.ringOfIntegers k F
  let A := B.restrictScalars k
  let alg := (inferInstance : Algebra k[X] B)
  let : Algebra k[X] A := alg
  have hb : Module.Finite k[X] B := IsIntegralClosure.finite k[X] (RatFunc k) F B
  have ht : Algebra.FiniteType k B := .trans (S := k[X]) inferInstance inferInstance
  have ex : (algebraMap k[X] A X : F) = x := aeval_X x
  have ha : Chart x A := by
    refine ⟨?_, FunctionField.ringOfIntegers.not_isField k F, fun hs _ hy ↦ int_transfer hs hy⟩
    exact ex ▸ (algebraMap k[X] A X).property
  exact ⟨A, _, (inferInstance : IsDedekindDomain B), (inferInstance : IsFractionRing B F),
    ht, ha, (inferInstance : IsScalarTower k[X] B F), (inferInstance : IsScalarTower k k[X] B),
    hb, ex⟩

/-- The normalization in `F` is a finite type Dedekind chart containing the parameter. -/
theorem chart [CharZero k] [IsAlgClosed k] [IsCurve k F] (hx : Nonconstant k x) :
    ∃ A : Subalgebra k F,
      IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType k A ∧ Chart x A := by
  obtain ⟨_, _, _, _, A, _, hd, hf, ht, ha, _⟩ := chart_full hx
  exact ⟨A, hd, hf, ht, ha⟩

end FunctionField

end AbcDConjecture.Vojta.Unbounded.Four
