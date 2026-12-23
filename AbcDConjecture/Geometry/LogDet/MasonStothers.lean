/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.FLT.MasonStothers
import Mathlib.RingTheory.Radical.Basic

/-! # Mason–Stothers with integer coefficients and distinct geometric roots -/

public section

open Polynomial UniqueFactorizationMonoid

namespace AbcDConjecture.LogDet

/-- Over `ℚ`, the degree of the polynomial radical is bounded by the number of distinct
geometric roots of the original nonzero polynomial. -/
private theorem natDegree_radical_le_rootSet_ncard {p : ℚ[X]} (hp : p ≠ 0) :
    (radical p).natDegree ≤ (p.rootSet (AlgebraicClosure ℚ)).ncard := by
  classical
  have hs : (radical p).Separable := PerfectField.separable_iff_squarefree.mpr squarefree_radical
  rw [← card_rootSet_eq_natDegree hs (IsAlgClosed.splits (k := AlgebraicClosure ℚ) _),
    Set.fintypeCard_eq_ncard]
  apply Set.ncard_le_ncard _ (p.rootSet_finite _)
  intro x hx
  obtain ⟨u, hu⟩ := (radical_dvd_self : radical p ∣ p)
  apply (mem_rootSet_of_ne hp).mpr
  rw [hu, map_mul, aeval_eq_zero_of_mem_rootSet hx, zero_mul]

/-- Mason–Stothers (§1, introductory prose).
For nonconstant integer polynomials `a + b = c` with `a` and `b` coprime over `ℚ`,
there are strictly more distinct geometric roots of `abc` than the largest of their degrees. -/
theorem mason_stothers (a b c : ℤ[X]) (h : a + b = c)
    (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) (hc : 0 < c.natDegree)
    (hab : IsCoprime (a.map (algebraMap ℤ ℚ)) (b.map (algebraMap ℤ ℚ))) :
    max (max a.natDegree b.natDegree) c.natDegree <
      ((a * b * c).rootSet (AlgebraicClosure ℚ)).ncard := by
  classical
  let f := algebraMap ℤ ℚ
  have hdeg (p : ℤ[X]) : (p.map f).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective p
  have hn (p : ℤ[X]) (hd : 0 < p.natDegree) : p.map f ≠ 0 :=
    ne_zero_of_natDegree_gt (by rwa [hdeg])
  have hz : a.map f + b.map f + -(c.map f) = 0 := by
    rw [← Polynomial.map_add, h, add_neg_cancel]
  obtain ⟨h₁, h₂, h₃⟩ | ⟨hda, _⟩ :=
    Polynomial.abc (hn a ha) (hn b hb) (neg_ne_zero.mpr (hn c hc)) hab hz
  · have hr := natDegree_radical_le_rootSet_ncard
      (mul_ne_zero (mul_ne_zero (hn a ha) (hn b hb)) (neg_ne_zero.mpr (hn c hc)))
    simp only [natDegree_neg, hdeg] at h₁ h₂ h₃
    have hm := max_lt (max_lt (Nat.lt_of_succ_le h₁) (Nat.lt_of_succ_le h₂)) (Nat.lt_of_succ_le h₃)
    simpa only [mul_neg, ← Polynomial.map_mul, rootSet_neg, f, rootSet_map] using hm.trans_le hr
  · exact (ha.ne' ((hdeg a).symm.trans (derivative_eq_zero.mp hda))).elim

end AbcDConjecture.LogDet
