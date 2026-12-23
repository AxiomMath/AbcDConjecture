/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Primitive polynomial representatives of projective tuples -/

public section

open Polynomial

namespace AbcDConjecture.Plane

/-- A tuple of nonzero rational functions has a polynomial representative with no common
root, obtained by clearing denominators and removing the common polynomial factor. -/
theorem rational_tuple_polynomials
    {K ι : Type*} [Field K] [Finite ι] [Nonempty ι]
    (x : ι → RatFunc K) (hx : ∀ i, x i ≠ 0) :
    ∃ (p : ι → Polynomial K) (c : RatFunc K), c ≠ 0 ∧
      (∀ i, p i ≠ 0) ∧ (∀ a : K, ∃ i, (p i).eval a ≠ 0) ∧
      ∀ i, algebraMap (Polynomial K) (RatFunc K) (p i) = c * x i := by
  classical
  let := Fintype.ofFinite ι
  let b : Polynomial K := ∏ i, (x i).denom
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (x i).denom_ne_zero
  have hdiv (i : ι) : (x i).denom ∣ b := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose q hq using hdiv
  let z : ι → Polynomial K := fun i ↦ (x i).num * q i
  let f := algebraMap (Polynomial K) (RatFunc K)
  have hz (i : ι) : f (z i) = f b * x i := by
    rw [hq i]
    simp only [z, map_mul]
    have hh : f (x i).num = x i * f (x i).denom :=
      (div_eq_iff (RatFunc.algebraMap_ne_zero (x i).denom_ne_zero)).mp
        (RatFunc.num_div_denom (x i))
    rw [hh]
    ac_rfl
  have hzn (i : ι) : z i ≠ 0 := by
    intro h
    simpa [h, f, RatFunc.algebraMap_ne_zero hb, hx i] using hz i
  let g := Finset.univ.gcd z
  have hd (i : ι) : g ∣ z i := Finset.gcd_dvd (Finset.mem_univ i)
  choose p hp using hd
  have hg : g ≠ 0 := by
    inhabit ι
    intro h
    exact hzn default (by simp [hp default, h])
  have hpn (i : ι) : p i ≠ 0 := by
    intro h
    exact hzn i (by simp [hp i, h])
  refine ⟨p, f b / f g, div_ne_zero (RatFunc.algebraMap_ne_zero hb)
    (RatFunc.algebraMap_ne_zero hg), hpn, ?_, ?_⟩
  · intro a
    by_contra! ha
    have hc : g * (X - C a) ∣ g := Finset.dvd_gcd fun i _ ↦ by
      rw [hp i]
      exact mul_dvd_mul_left g (dvd_iff_isRoot.mpr (ha i))
    have hu : IsUnit (X - C a) := isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp
      (by simpa using hc : g * (X - C a) ∣ g * 1))
    simpa using natDegree_eq_zero_of_isUnit hu
  · intro i
    have hzi := hz i
    rw [hp i, map_mul] at hzi
    apply (mul_left_cancel₀ (RatFunc.algebraMap_ne_zero hg))
    rw [hzi]
    calc
      f b * x i = (f g * (f b / f g)) * x i := by
        rw [mul_comm (f g), div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hg)]
      _ = f g * (f b / f g * x i) := mul_assoc ..

end AbcDConjecture.Plane
