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
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fin.Tuple.Basic
import AbcDConjecture.Transcendence.Shared.MvPolynomial.Support
import AbcDConjecture.Vojta.Unbounded.HigherAbc.ProjectiveInvariance

/-!
# Dehomogenization of the higher abc exceptional equation

Setting the first coordinate of a nonzero homogeneous polynomial to `1` gives a nonzero
polynomial of no larger total degree.
-/

namespace AbcDConjecture.Vojta.Unbounded.HigherAbc

open MvPolynomial

/-- Dehomogenization agrees with the original polynomial on the slice `x 0 = 1`. -/
public lemma slice {m : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin (m + 1)) ℚ}
    (hne : P ≠ 0) (hp : P.IsHomogeneous P.totalDegree) :
    ∃ q : MvPolynomial (Fin m) ℚ, q ≠ 0 ∧ q.totalDegree ≤ P.totalDegree ∧
      ∀ (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E),
        x 0 = 1 → aeval (x ∘ Fin.succ) q = aeval x P := by
  let rows : Fin (m + 1) → MvPolynomial (Fin m) ℚ := Fin.cons 1 X
  let q := bind₁ rows P
  have he (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E) (hx : x 0 = 1) :
      aeval (x ∘ Fin.succ) q = aeval x P := by
    dsimp only [q]
    rw [aeval_bind₁]
    congr 2
    funext i
    induction i using Fin.cases <;> simp [rows, hx]
  refine ⟨q, ?_, ?_, he⟩
  · obtain ⟨a, _, hn, h⟩ := avoiding (by omega) hne
    let t := (a 0)⁻¹
    have ht : t ≠ 0 := inv_ne_zero (hn _)
    have hx : (t • a) (Fin.castSucc 0) = 1 := inv_mul_cancel₀ (hn _)
    intro hz
    apply (avoid_smul_iff hp a ht).mpr h
    rw [← he ℚ _ hx, hz, map_zero]
  · simpa only [mul_one] using totalDegree_bind₁_le (x := rows)
      (n := 1) (by intro i; induction i using Fin.cases <;> simp [rows]) P

end AbcDConjecture.Vojta.Unbounded.HigherAbc
