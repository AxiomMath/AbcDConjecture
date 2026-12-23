/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Finiteness.Basic

/-! # The fourth generic jet row in Theorem 7.1 -/

namespace AbcDConjecture.Extended

/-- If the entries of a normalized tuple do not lie in an affine-linear system of logarithmic
coordinates, a second derivative increases its tangent-row rank, as used for the surface estimate
in the proof of Theorem 7.1. -/
public theorem second_jet_independent
    {k F J : Type*} [Field k] [Field F] [Algebra k F] [Finite J] {d : ℕ}
    (D : Fin d → Derivation k F F)
    (hc : ∀ z, (∀ i, D i z = 0) → z ∈ Set.range (algebraMap k F))
    (x : J → F) (base : J) (hx : x base = 1) (I : Fin d → J) (ht : ∀ j, x (I j) ≠ 0)
    (hcoord : ∀ i j, D i (x (I j)) = if i = j then x (I j) else 0)
    (hr : d + 2 ≤ Module.finrank k (Submodule.span k (Set.range x))) :
    ∃ i j, LinearIndependent F
      (Fin.cons (fun a ↦ D i (D j (x a))) (Fin.cons x (fun l a ↦ D l (x a)))) := by
  classical
  let t : Fin d → F := fun j ↦ x (I j)
  change ∀ j, t j ≠ 0 at ht
  change ∀ i j, D i (t j) = if i = j then t j else 0 at hcoord
  let v : Fin (d + 1) → J → F := Fin.cons x (fun l a ↦ D l (x a))
  have heval (c : Fin (d + 1) → F) (a : J) :
      (∑ l, c l • v l) a = c 0 * x a + ∑ l : Fin d, c l.succ * D l (x a) := by
    simp only [Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  have hbase (c : Fin (d + 1) → F) : (∑ l, c l • v l) base = c 0 := by
    simp [heval, hx]
  have hpivot (c : Fin (d + 1) → F) (l : Fin d) :
      (∑ m, c m • v m) (I l) = c 0 * t l + c l.succ * t l := by
    rw [heval]
    change c 0 * t l + ∑ m : Fin d, c m.succ * D m (t l) = _
    simp [hcoord, mul_ite]
  have hv : LinearIndependent F v := by
    refine Fintype.linearIndependent_iff.mpr fun c h ↦ ?_
    have h0 : c 0 = 0 := by simpa only [hbase, Pi.zero_apply] using congrFun h base
    refine Fin.cases h0 fun l ↦ ?_
    have hl := congrFun h (I l)
    rw [hpivot, h0, zero_mul, zero_add, Pi.zero_apply] at hl
    exact (mul_eq_zero.mp hl).resolve_right (ht l)
  by_contra h
  have hsecond (i j : Fin d) (a : J) : D i (D j (x a)) = if i = j then D j (x a) else 0 := by
    have hm : (fun b ↦ D i (D j (x b))) ∈ Submodule.span F (Set.range v) := by
      by_contra hn
      exact h ⟨i, j, hv.finCons hn⟩
    obtain ⟨c, hsum⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
    have h0 : c 0 = 0 := by simpa [hbase, hx] using congrFun hsum base
    have hcoeff (l : Fin d) : c l.succ = if i = j ∧ j = l then 1 else 0 := by
      have hl := congrFun hsum (I l)
      rw [hpivot, h0, zero_mul, zero_add] at hl
      change c l.succ * t l = D i (D j (t l)) at hl
      apply (mul_right_cancel₀ (ht l))
      rw [hl, hcoord j l]
      by_cases hjl : j = l
      · subst l
        by_cases hij : i = j <;> simp [hcoord, hij]
      · simp [hjl]
    have ha := (congrFun hsum a).symm
    rw [heval, h0, zero_mul, zero_add] at ha
    rw [ha]
    by_cases hij : i = j <;> simp [hcoeff, hij, ite_mul]
  have hquot (j : Fin d) (a : J) : D j (x a) / t j ∈ Set.range (algebraMap k F) := by
    apply hc
    intro i
    rw [Derivation.leibniz_div, hsecond, hcoord]
    by_cases hij : i = j <;> simp [hij, smul_eq_mul, mul_comm]
  let u : Fin (d + 1) → F := Fin.cons 1 t
  have hspan : Submodule.span k (Set.range x) ≤ Submodule.span k (Set.range u) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    choose c hcj using fun j ↦ hquot j a
    have hcoeff (j : Fin d) : D j (x a) = c j • t j := by
      simpa only [Algebra.smul_def] using (div_eq_iff (ht j)).mp (hcj j).symm
    obtain ⟨c₀, hc₀⟩ := hc (x a - ∑ j, c j • t j) (by
      intro i
      simp [map_sum, hcoord, smul_ite, hcoeff i])
    refine (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨Fin.cons c₀ c, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, u]
    rw [Algebra.smul_def, mul_one, hc₀, sub_add_cancel]
  let := Module.Finite.span_of_finite k (Set.finite_range u)
  have hle : Module.finrank k (Submodule.span k (Set.range x)) ≤ d + 1 :=
    (Submodule.finrank_mono hspan).trans (by
      simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := k) u)
  exact (Nat.not_succ_le_self (d + 1)) (hr.trans hle)

end AbcDConjecture.Extended
