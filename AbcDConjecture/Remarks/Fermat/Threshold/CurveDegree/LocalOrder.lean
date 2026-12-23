/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.RingTheory.Ideal.Operations

/-! # Local lengths and normalized orders

When the regular functions of a place are the image of a discrete valuation ring, the order
of a nonzero element is the length of the quotient by that element.
-/

namespace AbcDConjecture.Remarks.Fermat

open Vojta.Unbounded.Four

variable {K F R : Type} [Field K] [Field F] [Algebra K F]
  [CommRing R] [IsDomain R] [Algebra R F] [IsDiscreteValuationRing R]

/-- The coefficient of the zero divisor of a nonzero stalk value, in the place convention. -/
public theorem length_quotient_eq_order (P : Place K F)
    (hinj : Function.Injective (algebraMap R F))
    (hreg : ∀ x, P.Reg x ↔ x ∈ Set.range (algebraMap R F))
    {r : R} (hr : r ≠ 0) :
    ((Module.length R (R ⧸ Ideal.span {r})).toNat : ℤ) = P.ord (algebraMap R F r) := by
  let φ := algebraMap R F
  have hφ {s : R} (hs : s ≠ 0) : φ s ≠ 0 := (map_ne_zero_iff φ hinj).mpr hs
  have hn (s : R) : P.Reg (φ s) := (hreg _).mpr ⟨s, rfl⟩
  have hdvd {s t : R} (hs : s ≠ 0) (ht : t ≠ 0) :
      s ∣ t ↔ P.ord (φ s) ≤ P.ord (φ t) := by
    rw [← P.reg_div_iff (hφ ht) (hφ hs), hreg]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, by rw [map_mul, mul_div_cancel_left₀ _ (hφ hs)]⟩
    · rintro ⟨b, hb⟩
      exact ⟨b, hinj (by rw [map_mul, hb, ← mul_comm, div_mul_cancel₀ _ (hφ hs)])⟩
  obtain ⟨z, hz⟩ := P.exists_ord_one
  obtain ⟨t, ht⟩ := (hreg z).mp (by change 0 ≤ P.ord z; omega)
  have ht₁ : P.ord (φ t) = 1 := by rw [ht, hz]
  have ht₀ : t ≠ 0 := fun e => by simp [e, φ] at ht₁
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span {t} := by
    ext s
    rw [IsLocalRing.mem_maximalIdeal, Ideal.mem_span_singleton]
    by_cases hs : s = 0
    · simp [hs]
    change ¬ IsUnit s ↔ t ∣ s
    rw [hdvd ht₀ hs, ht₁, isUnit_iff_dvd_one, hdvd hs one_ne_zero, map_one, P.ord_one]
    have := hn s
    change 0 ≤ P.ord (φ s) at this
    omega
  let n := (P.ord (φ r)).toNat
  have hnr : (n : ℤ) = P.ord (φ r) := Int.toNat_of_nonneg (hn r)
  have hpow : P.ord (φ (t ^ n)) = P.ord (φ r) := by
    rw [map_pow, P.ord_pow, ht₁, mul_one, hnr]
  have hspan : Ideal.span {r} = IsLocalRing.maximalIdeal R ^ n := by
    rw [hmax, Ideal.span_singleton_pow, le_antisymm_iff, Ideal.span_singleton_le_span_singleton,
      Ideal.span_singleton_le_span_singleton, hdvd (pow_ne_zero _ ht₀) hr,
      hdvd hr (pow_ne_zero _ ht₀), hpow]
    exact ⟨le_rfl, le_rfl⟩
  rw [hspan, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  exact hnr

end AbcDConjecture.Remarks.Fermat
