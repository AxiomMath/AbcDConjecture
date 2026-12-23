/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Cast.Basic

/-! # Primitive representatives for the monomials in Remark 3 -/

namespace AbcDConjecture.Sparse

/-- A finite nonempty family of nonzero rationals has a primitive integral representative.
Remark 3 uses this normalization for the monomial values. -/
public theorem exists_primitive_representative
    {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℚ) (hu : ∀ i, u i ≠ 0) :
    ∃ (y : ι → ℤ) (q : ℚ), q ≠ 0 ∧ (∀ i, y i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (y i).natAbs) = 1 ∧ ∀ i, u i = q * y i := by
  let L : ℕ := ∏ i, (u i).den
  have hL : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr <|
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (u i).den_ne_zero
  have hden (i : ι) : (u i).den ∣ L :=
    Finset.dvd_prod_of_mem (fun j ↦ (u j).den) (Finset.mem_univ i)
  choose k hk using hden
  let a (i : ι) : ℤ := (u i).num * (k i : ℤ)
  have ha (i : ι) : u i * (L : ℚ) = (a i : ℚ) := by
    simp only [a, Int.cast_mul, Int.cast_natCast]
    rw [hk i, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
  have ha0 (i : ι) : a i ≠ 0 := by
    intro hi
    exact mul_ne_zero (hu i) hL (by simp only [ha i, hi, Int.cast_zero])
  let g := Finset.univ.gcd (fun i ↦ (a i).natAbs)
  have hg : g ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact Finset.gcd_ne_zero_iff.mpr ⟨i, Finset.mem_univ i, Int.natAbs_ne_zero.mpr (ha0 i)⟩
  have hgdvd (i : ι) : (g : ℤ) ∣ a i :=
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  choose y hy using hgdvd
  refine ⟨y, (g : ℚ) / L, div_ne_zero (Nat.cast_ne_zero.mpr hg) hL, ?_, ?_, ?_⟩
  · intro i hi
    exact ha0 i (by rw [hy i, hi, mul_zero])
  · have hscale : g = g * Finset.univ.gcd (fun i ↦ (y i).natAbs) := calc
      g = Finset.univ.gcd (fun i ↦ ((g : ℤ) * y i).natAbs) :=
        congrArg (fun f : ι → ℤ ↦ Finset.univ.gcd (fun i ↦ (f i).natAbs)) (funext hy)
      _ = _ := by simp only [Int.natAbs_mul, Int.natAbs_natCast, Finset.gcd_mul_left, normalize_eq]
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg) <| by
      simpa only [mul_one] using hscale.symm
  · intro i
    rw [div_mul_eq_mul_div₀]
    apply (eq_div_iff hL).mpr
    rw [ha i, hy i, Int.cast_mul, Int.cast_natCast]

end AbcDConjecture.Sparse
