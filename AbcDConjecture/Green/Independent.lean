/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Field.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Pairwise
import AbcDConjecture.Green.Circuit
import AbcDConjecture.Green.Minimal
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Fin.Pigeonhole

/-! # Independence of nonproportional meromorphic powers

The number of entries in a minimal dependence is bounded by the length of the ambient tuple.
For the stated exponent this puts the normalized dependence above the circuit threshold.
-/

public section

namespace AbcDConjecture.Green

/-- Nonzero, pairwise nonproportional powers selected from a tuple of length `N + 1` are
linearly independent over `ℂ` if the exponent is at least `N ^ 2`. -/
theorem powerSubfamily_linearIndependent {N d : ℕ} (hN : 1 ≤ N) (hd : N ^ 2 ≤ d)
    (h : Fin (N + 1) → Mero) :
    ∀ s : Finset (Fin (N + 1)), (∀ i ∈ s, h i ^ d ≠ 0) →
      (s : Set _).Pairwise (fun i j ↦ ¬ ∃ a : ℂ, a ≠ 0 ∧ h i ^ d = a • h j ^ d) →
      LinearIndependent ℂ (fun i : s ↦ h i ^ d) := by
  refine linearIndependent_pow_subfamily_of_no_circuits (h := h) ((Nat.pow_pos hN).trans_le hd) ?_
  intro m hm e he c hc y hsum hlast hind
  have hmN : m ≤ N := Nat.le_of_succ_le_succ (Fin.le_of_embedding e)
  have hgap : (m + 1) * (m - 1) < d := calc
    (m + 1) * (m - 1) = m ^ 2 - 1 := by
      rw [Nat.mul_sub_left_distrib, Nat.add_mul, Nat.mul_one, Nat.one_mul, pow_two]
      omega
    _ < m ^ 2 := Nat.sub_lt (Nat.pow_pos (by omega)) Nat.zero_lt_one
    _ ≤ N ^ 2 := Nat.pow_le_pow_left hmN 2
    _ ≤ d := hd
  exact no_power_circuit hm hgap y
    (fun j ↦ smul_ne_zero (hc j) (pow_ne_zero _ (div_ne_zero (he j) (he _))))
    (fun j ↦ ⟨c j, _, hc j, Algebra.smul_def _ _⟩) hsum hlast hind

end AbcDConjecture.Green
