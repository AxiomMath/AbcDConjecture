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
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Defs

/-! # Primitive integral coordinates on a rational chart -/

namespace AbcDConjecture.Sparse

private theorem gcd_natAbs_mul {ι : Type*} [Fintype ι] (a : ℤ) (x : ι → ℤ) :
    Finset.univ.gcd (fun i ↦ (a * x i).natAbs) =
      a.natAbs * Finset.univ.gcd (fun i ↦ (x i).natAbs) := by
  simp only [Int.natAbs_mul, Finset.gcd_mul_left, normalize_eq]

/-- A rational tuple has a unique primitive integral lift with positive first coordinate. -/
public theorem existsUnique_primitive_chart {n : ℕ}
    (r : Fin n → ℚ) : ∃! x : Fin (n + 1) → ℤ,
    0 < x 0 ∧ Finset.univ.gcd (fun i ↦ (x i).natAbs) = 1 ∧
      ∀ i, r i = (x i.succ : ℚ) / x 0 := by
  let q : ℕ := ∏ i, (r i).den
  have hq : 0 < q := Finset.prod_pos fun i _ ↦ (r i).pos
  have hd (i : Fin n) : (r i).den ∣ q :=
    Finset.dvd_prod_of_mem (fun j ↦ (r j).den) (Finset.mem_univ i)
  choose k hk using hd
  have hk0 (i : Fin n) : k i ≠ 0 := by
    intro h
    exact hq.ne' (by rw [hk i, h, mul_zero])
  let y : Fin (n + 1) → ℤ := Fin.cons (q : ℤ) (fun i ↦ (k i : ℤ) * (r i).num)
  have hy0 : 0 < y 0 := Int.natCast_pos.mpr hq
  have hy (i : Fin n) : r i = (y i.succ : ℚ) / y 0 := by
    calc
      r i = ((r i).num : ℚ) / (r i).den := (Rat.num_div_den _).symm
      _ = (y i.succ : ℚ) / y 0 := by
        simp only [y, Fin.cons_succ, Fin.cons_zero, Int.cast_mul, Int.cast_natCast]
        rw [hk i, Nat.cast_mul, mul_comm ((r i).den : ℚ)]
        exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (hk0 i))).symm
  let g := Finset.univ.gcd (fun i ↦ (y i).natAbs)
  have hg : 0 < g := Nat.pos_of_ne_zero <| Finset.gcd_ne_zero_iff.mpr
    ⟨0, Finset.mem_univ _, Int.natAbs_ne_zero.mpr hy0.ne'⟩
  have hg_dvd (i : Fin (n + 1)) : (g : ℤ) ∣ y i :=
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  choose x hx using hg_dvd
  have hg0 : ((g : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.ofNat_ne_zero.mpr hg.ne')
  have hx0 : 0 < x 0 :=
    pos_of_mul_pos_right (hx 0 ▸ hy0) (Int.natCast_nonneg g)
  have hxg : Finset.univ.gcd (fun i ↦ (x i).natAbs) = 1 := by
    have h := congrArg (fun v : Fin (n + 1) → ℤ ↦ Finset.univ.gcd (fun i ↦ (v i).natAbs))
      (funext hx)
    change g = Finset.univ.gcd (fun i ↦ ((g : ℤ) * x i).natAbs) at h
    rw [gcd_natAbs_mul, Int.natAbs_natCast] at h
    exact Nat.eq_of_mul_eq_mul_left hg (by rw [mul_one]; exact h.symm)
  have hxr (i : Fin n) : r i = (x i.succ : ℚ) / x 0 := by
    rw [hy i, hx i.succ, hx 0, Int.cast_mul, Int.cast_mul, mul_div_mul_left _ _ hg0]
  refine ⟨x, ⟨hx0, hxg, hxr⟩, ?_⟩
  rintro z ⟨hz0, hzg, hzr⟩
  have hcross (i : Fin (n + 1)) : z 0 * x i = x 0 * z i := by
    refine Fin.cases (mul_comm _ _) (fun j ↦ ?_) i
    have h := (div_eq_div_iff (Int.cast_ne_zero.mpr hx0.ne')
      (Int.cast_ne_zero.mpr hz0.ne')).mp ((hxr j).symm.trans (hzr j))
    apply Rat.intCast_injective
    simpa only [Int.cast_mul, mul_comm] using h
  have habs : (z 0).natAbs = (x 0).natAbs := by
    have h := congrArg (fun v : Fin (n + 1) → ℤ ↦ Finset.univ.gcd (fun i ↦ (v i).natAbs))
      (funext hcross)
    simpa only [gcd_natAbs_mul, hxg, hzg, mul_one] using h
  have hzero : z 0 = x 0 := by
    simpa only [Int.natAbs_of_nonneg hz0.le, Int.natAbs_of_nonneg hx0.le] using
      congrArg (fun a : ℕ ↦ (a : ℤ)) habs
  funext i
  exact (Int.eq_of_mul_eq_mul_left hx0.ne' (hzero ▸ hcross i)).symm

end AbcDConjecture.Sparse
