/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Nullstellensatz

/-! # Lower projective height estimate for binary forms without a common zero -/

namespace AbcDConjecture.Arithmetic

open MvPolynomial

private theorem homogeneousComponent_mul_right {σ R : Type*} [CommSemiring R]
    {M D : ℕ} (p : MvPolynomial σ R) {q : MvPolynomial σ R} (hq : q.IsHomogeneous D) :
    homogeneousComponent (M + D) (p * q) = homogeneousComponent M p * q := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have h : (monomial d r).IsHomogeneous d.degree := isHomogeneous_monomial r rfl
    rw [homogeneousComponent_of_mem (h.mul hq), homogeneousComponent_of_mem h]
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> simp
  | add p₁ p₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂]

/-- A base-point-free homogeneous system over the rationals does not decrease projective
height below a constant times the input height raised to its degree. -/
public theorem exists_mulHeight_lower
    {ι : Type*} [Finite ι] [Nonempty ι] {D : ℕ} (b : ι → MvPolynomial (Fin 2) ℚ)
    (hb : ∀ i, (b i).IsHomogeneous D)
    (hbase : ∀ v : Fin 2 → AlgebraicClosure ℚ, v ≠ 0 → ∃ i, MvPolynomial.aeval v (b i) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin 2 → ℚ,
      c * Height.mulHeight v ^ D ≤ Height.mulHeight (fun i ↦ MvPolynomial.eval v (b i)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let I := Ideal.span (Set.range b)
  have hpowers (k : Fin 2) : ∃ n : ℕ, (X k : MvPolynomial (Fin 2) ℚ) ^ n ∈ I := by
    apply Ideal.mem_radical_iff.mp
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ) I]
    refine mem_vanishingIdeal_iff.mpr fun v hv ↦ ?_
    have hv₀ : v = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := hbase v hne
      exact hi (mem_zeroLocus_iff.mp hv (b i) (Ideal.subset_span ⟨i, rfl⟩))
    simp [hv₀]
  choose n hn using hpowers
  -- Use a common exponent `M + D` at least as large as every `n k`.
  let M := Finset.univ.sup n
  have hmem (k : Fin 2) : (X k : MvPolynomial (Fin 2) ℚ) ^ (M + D) ∈ I :=
    I.pow_mem_of_pow_mem (hn k) ((Finset.le_sup (f := n) (Finset.mem_univ k)).trans
      (Nat.le_add_right M D))
  choose a ha using fun k ↦ Ideal.mem_span_range_iff_exists_fun.mp (hmem k)
  let q : Fin 2 × ι → MvPolynomial (Fin 2) ℚ := fun ⟨k, i⟩ ↦ homogeneousComponent M (a k i)
  have hq (ki : Fin 2 × ι) : (q ki).IsHomogeneous M := homogeneousComponent_isHomogeneous _ _
  have hident (k : Fin 2) : ∑ i, q (k, i) * b i = X k ^ (M + D) := by
    have hX : ((X k : MvPolynomial (Fin 2) ℚ) ^ (M + D)).IsHomogeneous (M + D) := by
      simpa only [one_mul] using (isHomogeneous_X ℚ k).pow (M + D)
    simpa only [map_sum, homogeneousComponent_mul_right _ (hb _), homogeneousComponent_eq_self hX]
      using congrArg (homogeneousComponent (M + D)) (ha k)
  obtain ⟨c, hc, hbound⟩ := Height.mulHeight_eval_ge' (N := D) hq
  refine ⟨c, hc, fun v ↦ hbound b (x := v) fun k ↦ ?_⟩
  simpa only [map_sum, map_mul, map_pow, eval_X] using congrArg (eval v) (hident k)

end AbcDConjecture.Arithmetic
