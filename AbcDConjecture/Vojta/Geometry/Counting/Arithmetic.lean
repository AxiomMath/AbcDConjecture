/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Valuation.ValuationSubring
import AbcDConjecture.Transcendence.Arith.Place.Padic
import AbcDConjecture.Transcendence.Arith.Place.Value
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Topology.Order.OrderClosed

/-!
# Arithmetic of counting models

Valuation-ring membership and units can be
read from the normalized absolute value. For finitely many excluded primes, the ring of
`S`-integers is generated over the integers of the number field by one reciprocal.
-/

public section

open Filter IsDedekindDomain NumberField
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta

namespace Geometry

variable {K : Type} [Field K] [NumberField K]

/-- The valuation ring at a finite place consists of the elements of absolute value at most one. -/
lemma mem_finRing (w : FinPlace K) (a : K) :
    a ∈ (w.valuation K).valuationSubring ↔ w.abv a ≤ 1 :=
  (Valuation.mem_valuationSubring_iff _ _).trans (w.abv_le_one_iff a).symm

/-- An element of the valuation ring at a finite place is a unit precisely when its absolute
value is at least one. -/
lemma val_unit (w : FinPlace K) (a : (w.valuation K).valuationSubring) :
    IsUnit a ↔ 1 ≤ w.abv a := by
  rw [← map_one w.abv, w.abv_le_iff, map_one, ← not_iff_not, not_le]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

/-- The ring of `S`-integers of a number field, for finite `S`, is of finite type over `ℤ`. -/
lemma countingBase_finiteType (S : Finset (FinPlace K)) :
    Algebra.FiniteType ℤ ((S : Set (FinPlace K)).integer K) := by
  classical
  obtain ⟨n, hn, h⟩ := FinPlace.exists_common_principal_pow K
  choose f hf using h
  have flt (v : FinPlace K) : v.abv (f v) < 1 := by
    rw [v.abv_of_span_eq_pow (hf v)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ v.one_lt_step hn.ne')
  have fnz (v : FinPlace K) : (f v : K) ≠ 0 := by
    rw [Ne, ← v.abv.eq_zero, v.abv_of_span_eq_pow (hf v)]
    exact inv_ne_zero (pow_ne_zero n v.step_pos.ne')
  let a : K := ∏ v ∈ S, (f v : K)
  have anz : a ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => fnz v)
  have alt (v : FinPlace K) (hv : v ∈ S) : v.abv a < 1 := by
    unfold a
    rw [map_prod, Finset.prod_eq_single_of_mem v hv]
    · exact flt v
    · intro w _ h
      exact FinPlace.abv_of_span_eq_pow_ne (hf w) h.symm
  have aeq (v : FinPlace K) (hv : v ∉ S) : v.abv a = 1 := by
    unfold a
    rw [map_prod]
    exact Finset.prod_eq_one fun w hw =>
      FinPlace.abv_of_span_eq_pow_ne (hf w) (ne_of_mem_of_not_mem hw hv).symm
  refine Algebra.FiniteType.trans (S := 𝓞 K) inferInstance ?_
  rw [← Subalgebra.fg_iff_finiteType, Subalgebra.fg_def]
  refine ⟨{a⁻¹}, Set.finite_singleton _, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    intro v hv
    rw [← FinPlace.abv_le_one_iff, map_inv₀, aeq v hv, inv_one]
  intro x hx
  have sx : ∀ᶠ i : ℕ in atTop, ∀ v ∈ S, v.abv (x * a ^ i) ≤ 1 := by
    rw [eventually_all_finset]
    intro v hv
    simp_rw [map_mul, map_pow]
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.abv.nonneg _) (alt v hv)).const_mul
      (v.abv x)
    rw [mul_zero] at hlim
    exact hlim.eventually_le_const one_pos
  obtain ⟨i, hi⟩ := sx.exists
  have hy : _root_.IsIntegral ℤ (x * a ^ i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    by_cases hv : v ∈ S
    · exact hi _ hv
    rw [map_mul, map_pow, aeq v hv, one_pow, mul_one, FinPlace.abv_le_one_iff]
    exact hx _ hv
  let y : 𝓞 K := ⟨_, hy⟩
  have e : x = algebraMap (𝓞 K) K y * (a⁻¹) ^ i := by
    change x = x * _ * _
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ anz, one_pow, mul_one]
  rw [e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (pow_mem (Algebra.subset_adjoin (Set.mem_singleton a⁻¹)) _)

end Geometry

end AbcDConjecture.Vojta
