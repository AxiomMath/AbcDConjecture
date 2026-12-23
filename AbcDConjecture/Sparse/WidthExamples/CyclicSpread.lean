/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! # An integral spread bound for a cyclic triple -/

namespace AbcDConjecture.Sparse

private lemma gap_of_cyclic_lt {a M m s t : ℤ} (ha : 2 ≤ a) (hs : s ≤ M) (ht : m ≤ t)
    (h : a * M + t - (a * m + s) < a) : M ≤ m + 1 := by
  by_contra! h'
  have hh : 0 ≤ M - m - 2 := by omega
  nlinarith [mul_nonneg (show 0 ≤ a - 2 by omega) hh]

/-- Some ordered pair of values of the cyclic triple differs by at least `a`. -/
public theorem cyclic_spread_bounds {a x y z : ℤ}
    (ha : 2 ≤ a) (h : ¬ (x = y ∧ y = z)) :
    let v := ![a * x + y, a * y + z, a * z + x]
    ∃ i j : Fin 3, a ≤ v i - v j := by
  dsimp only
  by_contra! hlt
  have h01 := hlt 0 1
  have h02 := hlt 0 2
  have h10 := hlt 1 0
  have h12 := hlt 1 2
  have h20 := hlt 2 0
  have h21 := hlt 2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h01 h02 h10 h12 h20 h21
  have close : x - 1 ≤ y ∧ y ≤ x + 1 ∧ x - 1 ≤ z ∧ z ≤ x + 1 := by
    rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
      rcases le_total x z with hxz | hzx
    all_goals first
      | omega
      | have hh := gap_of_cyclic_lt ha (by omega) (by omega) h01; omega
      | have hh := gap_of_cyclic_lt ha (by omega) (by omega) h02; omega
      | have hh := gap_of_cyclic_lt ha (by omega) (by omega) h10; omega
      | have hh := gap_of_cyclic_lt ha (by omega) (by omega) h12; omega
      | have hh := gap_of_cyclic_lt ha (by omega) (by omega) h20; omega
      | have hh := gap_of_cyclic_lt ha (by omega) (by omega) h21; omega
  have hy : y = x - 1 ∨ y = x ∨ y = x + 1 := by omega
  have hz : z = x - 1 ∨ z = x ∨ z = x + 1 := by omega
  rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    subst y <;> subst z <;> simp only [mul_add, mul_sub, mul_one] at * <;>
    first | exact h ⟨trivial, trivial⟩ | omega

end AbcDConjecture.Sparse
