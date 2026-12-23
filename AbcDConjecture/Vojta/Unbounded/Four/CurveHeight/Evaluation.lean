/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Filter.Prod

/-!
# Arithmetic field containing given evaluations on a curve

For any fixed finite list of functions, off a finite set, up to fixed finite field extension
it suffices to include the evaluations of function-field generators.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.CurveHeight

open Filter

universe u v

variable {k : Type u} [Field k] [CharZero k]

variable {F : Type v} [Field F] [Algebra k F] [IsCurve k F] [FinitenessOfSupport.{u, v} k]

private lemma res_mem_aux (S : Set F) (hS : IntermediateField.adjoin k S = ⊤) (x : F) :
    ∀ᶠ a : Finset k × Place k F in atTop ×ˢ cofinite, ∀ E : IntermediateField ℚ k,
      (∀ y ∈ a.1, y ∈ E) → (∀ y ∈ S, a.2.res y ∈ E) → a.2.res x ∈ E := by
  classical
  have hx : x ∈ IntermediateField.adjoin k S := by rw [hS]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact .of_forall fun _ _ _ h ↦ h x hx
  | algebraMap c =>
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop ({c} : Finset k))]
      with a ha E hc _
    rw [Place.res_algebraMap]
    exact hc c (ha (Finset.mem_singleton_self _))
  | inv x _ ih =>
    filter_upwards [ih] with a ih E hc h
    rw [Place.res_inv]
    exact E.inv_mem (ih E hc h)
  | add x y _ _ ih jh =>
    filter_upwards [tendsto_snd.eventually (eventually_reg x),
      tendsto_snd.eventually (eventually_reg y), ih, jh] with a hx hy ih jh E hc h
    rw [a.2.res_add hx hy]
    exact E.add_mem (ih E hc h) (jh E hc h)
  | mul x y _ _ ih jh =>
    filter_upwards [tendsto_snd.eventually (eventually_reg x),
      tendsto_snd.eventually (eventually_reg y), ih, jh] with a hx hy ih jh E hc h
    rw [a.2.res_mul hx hy]
    exact E.mul_mem (ih E hc h) (jh E hc h)

/-- Off a finite set, residues of a generating family control those of any finite set,
after enlarging the field of constants by a fixed number field. -/
public lemma res_mem [Algebra.IsAlgebraic ℚ k] (S : Set F) (hS : IntermediateField.adjoin k S = ⊤)
    (s : Finset F) :
    ∃ E₀ : IntermediateField ℚ k, NumberField E₀ ∧
      ∀ᶠ P : Place k F in cofinite, ∀ E ≥ E₀, (∀ x ∈ S, P.res x ∈ E) → ∀ x ∈ s, P.res x ∈ E := by
  classical
  have hev : ∀ᶠ a : Finset k × Place k F in atTop ×ˢ cofinite, ∀ x ∈ s, ∀ E : IntermediateField ℚ k,
      (∀ y ∈ a.1, y ∈ E) → (∀ y ∈ S, a.2.res y ∈ E) → a.2.res x ∈ E :=
    s.eventually_all.mpr fun x _ ↦ res_mem_aux S hS x
  obtain ⟨t, ht⟩ := hev.curry.exists
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (t : Set k)) :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ ↦ Algebra.IsIntegral.isIntegral _)
  refine ⟨_, NumberField.of_module_finite ℚ (IntermediateField.adjoin ℚ (t : Set k)), ?_⟩
  filter_upwards [ht] with P ht E hE h x hx
  exact ht x hx E (fun y hy ↦ hE (IntermediateField.subset_adjoin _ _ hy)) h

end AbcDConjecture.Vojta.Unbounded.Four.CurveHeight
