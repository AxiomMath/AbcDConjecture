/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Push
import AbcDConjecture.ABC.Curve.HomogeneousEvaluation

/-!
# Projective invariance of the higher abc exceptional equation

A nonzero polynomial can be avoided by a rational zero-sum tuple with no zero coordinates.
For a homogeneous polynomial, avoidance is invariant under nonzero rescaling.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.HigherAbc

open MvPolynomial

variable {n : ℕ}

/-- Every nonzero proposed exceptional equation can be avoided by a rational point with all
coordinates nonzero. -/
lemma avoiding (hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℚ} (hP : P ≠ 0) :
    ∃ a : Fin (n + 1) → ℚ, ∑ i, a i = 0 ∧ (∀ i, a i ≠ 0) ∧ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  rw [Ne, funext_set_iff (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)] at hP
  push Not at hP
  obtain ⟨x, hx, hP⟩ := hP
  rw [map_zero] at hP
  have xpos (i) : 0 < x i := hx _ trivial
  have : NeZero n := ⟨by omega⟩
  refine ⟨Fin.snoc x (-(∑ i, x i)), ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last, neg_ne_zero]
      exact (Finset.sum_pos (fun i _ => xpos i) Finset.univ_nonempty).ne'
    · rw [Fin.snoc_castSucc]
      exact (xpos i).ne'
  · rw [aeval_eq_eval]
    simpa only [Fin.snoc_comp_castSucc] using hP

/-- Rescaling the tuple by a nonzero scalar preserves avoidance of a homogeneous equation. -/
lemma avoid_smul_iff {E : Type} [Field E] [CharZero E] {P : MvPolynomial (Fin n) ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (a : Fin (n + 1) → E) {t : E} (ht : t ≠ 0) :
    aeval ((t • a) ∘ Fin.castSucc) P ≠ 0 ↔ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  change aeval (t • (a ∘ Fin.castSucc)) P ≠ 0 ↔ _
  rw [AbcDConjecture.ABC.Curve.aeval_smul hp, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ ht)]

end AbcDConjecture.Vojta.Unbounded.HigherAbc
