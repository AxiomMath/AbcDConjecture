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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Semigroup
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic

/-! # Nonconstant projections of a diagonal surface -/

public section

open scoped BigOperators
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

/-- Every root of a positive power equation with constant right-hand side is constant. -/
private theorem mem_bot_of_pow_mem_bot {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] {z : F} {n : ℕ} (hn : 0 < n)
    (hz : z ^ n ∈ (⊥ : IntermediateField K F)) : z ∈ (⊥ : IntermediateField K F) := by
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hz
  let p := Polynomial.X ^ n - Polynomial.C c
  have hroot : z ∈ p.rootSet F :=
    (Polynomial.monic_X_pow_sub_C c hn.ne').mem_rootSet.mpr (by simp [hc])
  have hsplit : (p.map (algebraMap K K)).Splits := IsAlgClosed.splits _
  rw [← hsplit.image_rootSet_algebraMap] at hroot
  obtain ⟨d, _, hd⟩ := hroot
  exact IntermediateField.mem_bot.mpr ⟨d, hd⟩

/-- Forgetting one of the four homogeneous coordinates cannot contract a curve on a
nondegenerate diagonal hypersurface. -/
theorem projection_nonconstant {K F : Type*}
    [Field K] [IsAlgClosed K] [Field F] [Algebra K F] {n : ℕ} (hn : 0 < n)
    (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0)
    (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j)) (l : Fin 4) :
    ∃ i j, i ≠ l ∧ j ≠ l ∧ x j ≠ 0 ∧ Nonconstant K (x i / x j) := by
  obtain ⟨i, j, hj, hij⟩ := hnc
  have ha (k : Fin 4) : algebraMap K F (a k : K) ≠ 0 :=
    (map_ne_zero (algebraMap K F)).2 (a k).ne_zero
  -- The omitted entry cannot be the only nonzero one.
  obtain ⟨b, hbl, hb⟩ : ∃ b, b ≠ l ∧ x b ≠ 0 := by
    by_contra h
    have hzero (k : Fin 4) (hkl : k ≠ l) : x k = 0 := by
      by_contra hk
      exact h ⟨k, hkl, hk⟩
    exact (mul_ne_zero (ha j) (pow_ne_zero n hj))
      (Finset.eq_zero_of_sum_eq_zero (a := l) hs
        (fun k _ hkl => by simp [hzero k hkl, hn.ne']) j (Finset.mem_univ j))
  by_contra hproj
  let C : IntermediateField K F := ⊥
  have hretained (k : Fin 4) (hkl : k ≠ l) : x k / x b ∈ C := by
    apply IntermediateField.mem_bot.mpr
    by_contra hk
    exact hproj ⟨k, b, hkl, hbl, hb, hk⟩
  let f (k : Fin 4) : F := algebraMap K F (a k : K) * (x k / x b) ^ n
  have hnormalized : ∑ k, f k = 0 := by
    simp only [f, div_pow, ← mul_div_assoc, ← Finset.sum_div, hs, zero_div]
  have hlast : f l = -(∑ k ∈ Finset.univ.erase l, f k) :=
    add_eq_zero_iff_eq_neg'.mp
      ((Finset.sum_erase_add Finset.univ f (Finset.mem_univ l)).trans hnormalized)
  have hsum : (∑ k ∈ Finset.univ.erase l, f k) ∈ C := by
    apply C.sum_mem
    intro k hk
    exact C.mul_mem (C.algebraMap_mem _) (pow_mem (hretained k (Finset.ne_of_mem_erase hk)) n)
  have homitted : x l / x b ∈ C := by
    apply mem_bot_of_pow_mem_bot hn
    have heq : (x l / x b) ^ n = -(∑ k ∈ Finset.univ.erase l, f k) / algebraMap K F (a l : K) :=
      (eq_div_iff (ha l)).2 ((mul_comm _ _).trans hlast)
    rw [heq]
    exact C.div_mem (C.neg_mem hsum) (C.algebraMap_mem _)
  have hall (k : Fin 4) : x k / x b ∈ C := by
    by_cases hkl : k = l
    · exact hkl ▸ homitted
    · exact hretained k hkl
  apply hij
  apply IntermediateField.mem_bot.mp
  rw [← div_div_div_cancel_right₀ hb (x i) (x j)]
  exact C.div_mem (hall i) (hall j)

end AbcDConjecture.Plane
