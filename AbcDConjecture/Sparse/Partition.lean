/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Partial
public import AbcDConjecture.Sparse.WidthRational.Points
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.Push

/-! # Remark 8.1: the partition of the support at an excluded zero -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- Remark 8.1. An excluded rational zero kills both blocks of a proper partition. -/
public theorem excluded_iff_vanishing_partition {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (r : Fin n → ℚ) (hr : eval₂ (Int.castRingHom ℚ) r f = 0) :
    r ∉ rationalPowerPoints f 1 ↔ ∃ I J : Finset (Fin n →₀ ℕ),
      I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧ I ∪ J = f.support ∧
      eval₂ (Int.castRingHom ℚ) r (partialForm f I) = 0 ∧
      eval₂ (Int.castRingHom ℚ) r (partialForm f J) = 0 := by
  classical
  simp only [rationalPowerPoints, Set.mem_ofPred_eq, pow_one, hr, true_and]
  constructor
  · intro h
    push Not at h
    obtain ⟨I, hI, hsub, hz⟩ := h
    have hJ : (f.support \ I).Nonempty := Finset.sdiff_nonempty.mpr hsub.not_ge
    refine ⟨I, f.support \ I, hI, hJ, Finset.disjoint_sdiff, ?_, hz, ?_⟩
    · exact Finset.union_sdiff_of_subset hsub.subset
    · have hs : partialForm f (f.support \ I) + partialForm f I = f := by
        unfold partialForm
        rw [Finset.sum_sdiff hsub.subset, support_sum_monomial_coeff]
      have hv := congrArg (eval₂ (Int.castRingHom ℚ) r) hs
      rwa [eval₂_add, hz, add_zero, hr] at hv
  · rintro ⟨I, J, hI, hJ, hdisj, hunion, hz, -⟩ h
    have hIlt : I ⊂ f.support := by
      rw [← hunion]
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
      obtain ⟨j, hj⟩ := hJ
      intro heq
      exact Finset.disjoint_left.mp hdisj (heq ▸ Finset.mem_union_right I hj) hj
    exact h I hI hIlt hz

end AbcDConjecture.Sparse
