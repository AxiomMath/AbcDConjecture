/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.WidthRational.Points
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Finite.Basic
import AbcDConjecture.Sparse.Partition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Single

/-! # Remark 8.1: a line of excluded rational zeros -/

namespace AbcDConjecture.Sparse

open MvPolynomial

private theorem support_add_disjoint {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {p q : MvPolynomial σ R} (h : Disjoint p.support q.support) :
    (p + q).support = p.support ∪ q.support :=
  Finsupp.support_add_eq h

private theorem partialForm_add_support_left {σ R : Type*} [CommSemiring R]
    {p q : MvPolynomial σ R} (h : Disjoint p.support q.support) :
    partialForm (p + q) p.support = p := by
  unfold partialForm
  calc
    _ = ∑ a ∈ p.support, monomial a (p.coeff a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hz : q.coeff a = 0 := notMem_support_iff.mp (Finset.disjoint_left.mp h ha)
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hz, add_zero]
    _ = p := support_sum_monomial_coeff p

/-- Remark 8.1. The two displayed partial equations admit the entire diagonal line. -/
public theorem affine_partial_power_family
    {D : ℕ} (hD : 0 < D) :
    let x := X (R := ℤ) (0 : Fin 3)
    let y := X (R := ℤ) (1 : Fin 3)
    let z := X (R := ℤ) (2 : Fin 3)
    let f := x ^ D + y ^ D - z ^ D - 1
    ∃ I J : Finset (Fin 3 →₀ ℕ), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = f.support ∧
      partialForm f I = x ^ D - z ^ D ∧ partialForm f J = y ^ D - 1 ∧
      (∀ t : ℚ, eval₂ (Int.castRingHom ℚ) ![t, 1, t] (partialForm f I) = 0 ∧
        eval₂ (Int.castRingHom ℚ) ![t, 1, t] (partialForm f J) = 0) ∧
      {r : Fin 3 → ℚ | eval₂ (Int.castRingHom ℚ) r f = 0 ∧
        r ∉ rationalPowerPoints f 1}.Infinite := by
  classical
  intro x y z f
  let p := x ^ D - z ^ D
  let q := y ^ D - 1
  have hf : p + q = f := by
    simp only [p, q, f, sub_eq_add_neg]
    ac_rfl
  have hsep (i j : Fin 3) (hij : i ≠ j) : Finsupp.single i D ≠ Finsupp.single j D :=
    fun h ↦ hij (Finsupp.single_left_injective hD.ne' h)
  have hn (i : Fin 3) : Finsupp.single i D ≠ 0 := Finsupp.single_ne_zero.mpr hD.ne'
  have hp : p.support = {Finsupp.single 0 D, Finsupp.single 2 D} := by
    dsimp [p, x, z]
    rw [sub_eq_add_neg, support_add_disjoint]
    · simp [support_X_pow]
    · simp [support_X_pow, hsep 0 2 (by decide)]
  have hq : q.support = {Finsupp.single 1 D, 0} := by
    dsimp [q, y]
    rw [sub_eq_add_neg, support_add_disjoint]
    · simp [support_X_pow]
    · simp [support_X_pow, hn 1]
  have hd : Disjoint p.support q.support := by
    rw [hp, hq]
    simp [hsep 1 0 (by decide), hsep 1 2 (by decide), (hn 0).symm, (hn 2).symm]
  have hu : p.support ∪ q.support = f.support := hf ▸ (support_add_disjoint hd).symm
  have hI : partialForm f p.support = p := hf ▸ partialForm_add_support_left hd
  have hJ : partialForm f q.support = q := by
    rw [← hf, add_comm]
    exact partialForm_add_support_left hd.symm
  let r (t : ℚ) : Fin 3 → ℚ := ![t, 1, t]
  have hz (t : ℚ) : eval₂ (Int.castRingHom ℚ) (r t) (partialForm f p.support) = 0 ∧
      eval₂ (Int.castRingHom ℚ) (r t) (partialForm f q.support) = 0 := by
    simp [hI, hJ, p, q, x, y, z, r, eval₂_pow]
  have hIp : p.support.Nonempty := by rw [hp]; exact Finset.insert_nonempty _ _
  have hJq : q.support.Nonempty := by rw [hq]; exact Finset.insert_nonempty _ _
  refine ⟨p.support, q.support, hIp, hJq, hd, hu, hI, hJ, hz, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := r) (fun _ _ h ↦ congrFun h 0) ?_
  intro t
  have hrt : eval₂ (Int.castRingHom ℚ) (r t) f = 0 := by
    rw [← hf, eval₂_add, ← hI, ← hJ, (hz t).1, (hz t).2, add_zero]
  exact ⟨hrt, (excluded_iff_vanishing_partition f (r t) hrt).mpr
    ⟨p.support, q.support, hIp, hJq, hd, hu, hz t⟩⟩

end AbcDConjecture.Sparse
