/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.Rows
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Derivation.Basic

/-! # Lower-order terms under rescaling the coordinates and derivations -/

public section

namespace AbcDConjecture.LogDet

variable {k K H J : Type*} [Field k] [Field K] [Algebra k K]

private def derivRow (d : Derivation k K K) (v : J → K) : J → K := fun j ↦ d (v j)

private theorem derivRow_add (d : Derivation k K K) (u v : J → K) :
    derivRow d (u + v) = derivRow d u + derivRow d v := by
  funext j
  exact map_add d (u j) (v j)

private theorem derivRow_smul (d : Derivation k K K) (a : K) (v : J → K) :
    derivRow d (a • v) = d a • v + a • derivRow d v := by
  funext j
  change d (a * v j) = d a * v j + a * d (v j)
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (v j) (d a), add_comm]

private theorem row_cons (D : H → Derivation k K K) (x : J → K) (c : J → k)
    (i : H) (w : List H) : row D x c (i :: w) = derivRow (D i) (row D x c w) := by
  funext j
  exact (D i).map_smul (c j) _ |>.symm

private def shorterRowSpan (D : H → Derivation k K K) (x : J → K) (c : J → k)
    (n : ℕ) : Submodule K (J → K) :=
  Submodule.span K {v | ∃ w : List H, w.length < n ∧ row D x c w = v}

private theorem row_mem_shorterRowSpan (D : H → Derivation k K K) (x : J → K) (c : J → k)
    {w : List H} {n : ℕ} (hw : w.length < n) : row D x c w ∈ shorterRowSpan D x c n :=
  Submodule.subset_span ⟨w, hw, rfl⟩

private theorem derivRow_mem_shorterRowSpan (D : H → Derivation k K K) (x : J → K)
    (c : J → k) (i : H) {n : ℕ} {v : J → K} (hv : v ∈ shorterRowSpan D x c n) :
    derivRow (D i) v ∈ shorterRowSpan D x c (n + 1) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    rw [← row_cons]
    exact row_mem_shorterRowSpan D x c (Nat.succ_lt_succ hw)
  | zero =>
    have hzero : derivRow (D i) (0 : J → K) = 0 := funext fun _ ↦ map_zero (D i)
    rw [hzero]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [derivRow_add]
    exact Submodule.add_mem _ hu hv
  | smul a v hv ih =>
    rw [derivRow_smul]
    have hle : shorterRowSpan D x c n ≤ shorterRowSpan D x c (n + 1) := by
      apply Submodule.span_mono
      rintro _ ⟨w, hw, he⟩
      exact ⟨w, Nat.lt_succ_of_lt hw, he⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hle hv)) (Submodule.smul_mem _ _ ih)

/-- Changing frames rescales a row by its principal coefficient, modulo shorter rows for
the same relation. -/
theorem row_gauge {k K H J : Type*} [Field k] [Field K]
    [Algebra k K] (D : H → Derivation k K K) (x : J → K) (c : J → k) (w : List H) (b h : K) :
    row (fun j ↦ h • D j) (b • x) c w - (b * h ^ w.length) • row D x c w ∈
      Submodule.span K {v | ∃ w' : List H, w'.length < w.length ∧ row D x c w' = v} := by
  change _ ∈ shorterRowSpan D x c w.length
  induction w with
  | nil =>
    have hnil : row (fun j ↦ h • D j) (b • x) c [] = b • row D x c [] := by
      funext j
      exact smul_comm (c j) b (x j)
    simpa only [hnil, List.length_nil, pow_zero, mul_one, sub_self] using
      (shorterRowSpan D x c 0).zero_mem
  | cons i w ih =>
    let a := b * h ^ w.length
    let v := row (fun j ↦ h • D j) (b • x) c w - a • row D x c w
    have hv : v ∈ shorterRowSpan D x c w.length := ih
    have hcoeff : h * a = b * h ^ (i :: w).length := by
      simp only [a, List.length_cons, pow_succ]
      ac_rfl
    have hexpand : row (fun j ↦ h • D j) (b • x) c (i :: w) =
        (h • derivRow (D i) v + (h * D i a) • row D x c w) +
          (h * a) • row D x c (i :: w) := calc
      _ = h • derivRow (D i) (row (fun j ↦ h • D j) (b • x) c w) := by
        rw [row_cons]
        rfl
      _ = h • derivRow (D i) (v + a • row D x c w) := by
        rw [show v + a • row D x c w = _ from sub_add_cancel _ _]
      _ = _ := by
        simp only [derivRow_add, derivRow_smul, ← row_cons D x c i w, smul_add, smul_smul,
          add_assoc]
    rw [hexpand, ← hcoeff, add_sub_cancel_right]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (derivRow_mem_shorterRowSpan D x c i hv))
      (Submodule.smul_mem _ _ (row_mem_shorterRowSpan D x c ?_))
    exact Nat.lt_succ_self _

end AbcDConjecture.LogDet
