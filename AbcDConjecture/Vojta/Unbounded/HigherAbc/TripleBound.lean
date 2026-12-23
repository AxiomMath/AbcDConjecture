/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Operations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.FinCases

/-! # Bounded height of exceptional triples
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.HigherAbc

open MvPolynomial AbcDConjecture.Transcendence.Arith

/-- The normalized zero-sum triples on a nonzero univariate exceptional equation have bounded
height, uniformly in the number field. -/
lemma tripleBound {Q : MvPolynomial (Fin 1) ℚ} (hQ : Q ≠ 0) :
    ∃ D : ℝ, ∀ (E : Type) [Field E] [NumberField E] (a : Fin 3 → E),
      a 0 = 1 → ∑ i, a i = 0 →
      aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q = 0 → tupleHeight a ≤ D := by
  let S := {x : AlgebraicClosure ℚ | aeval (fun _ => x) Q = 0}
  have hS : S.Finite := by
    by_contra hinf
    let f := algebraMap ℚ (AlgebraicClosure ℚ)
    apply hQ
    apply map_injective f f.injective
    apply funext_set (fun _ => S) (fun _ => hinf)
    intro x hx
    rw [map_zero, map_zero, eval_map]
    have eq : x = fun _ => x 0 := _root_.funext fun i => congrArg x (Subsingleton.elim i 0)
    rw [eq]
    exact hx 0 (Set.mem_univ 0)
  obtain ⟨D, hD⟩ := (hS.image (fun x => projectiveHeight ![1, x, -(1 + x)])).bddAbove
  refine ⟨D, fun E _ _ a h0 hsum haz => ?_⟩
  let j : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have hmem : j (a 1) ∈ S := by
    have h := comp_aeval_apply (a ∘ Fin.succ ∘ Fin.castSucc) j Q
    have eq : (fun i : Fin 1 => j ((a ∘ Fin.succ ∘ Fin.castSucc) i)) = fun _ => j (a 1) := by
      funext i
      fin_cases i
      rfl
    rw [eq, haz, map_zero] at h
    exact h.symm
  have h2 : a 2 = -(1 + a 1) := by
    rw [Fin.sum_univ_three, h0] at hsum
    exact (neg_eq_of_add_eq_zero_right hsum).symm
  have eq : (fun i => j (a i)) = ![1, j (a 1), -(1 + j (a 1))] := by
    funext i
    fin_cases i <;> simp [h0, h2]
  rw [tupleHeight_eq, ← projectiveHeight_map j a, eq]
  exact hD (Set.mem_image_of_mem _ hmem)

end AbcDConjecture.Vojta.Unbounded.HigherAbc
