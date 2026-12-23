/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FinCases

/-! # Cancellation of complementary vector pairs -/

public section

open scoped BigOperators

namespace AbcDConjecture.Plane

/-- If no triple supports a full relation among four nonzero vectors of rank at most two
summing to zero, the vectors cancel in pairs. -/
theorem cancellation_of_rank_le_two {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] (v : Fin 4 → V) (hne : ∀ i, v i ≠ 0)
    (hs : ∑ i, v i = 0) (hr : Module.finrank K (Submodule.span K (Set.range v)) ≤ 2)
    (ht : ∀ (p : Fin 3 ↪ Fin 4) (c : Fin 3 → Kˣ), ∑ i, (c i : K) • v (p i) ≠ 0) :
    ∃ p : Equiv.Perm (Fin 4), v (p 0) + v (p 1) = 0 ∧ v (p 2) + v (p 3) = 0 := by
  let e : Fin 3 ↪ Fin 4 := Fin.castSuccEmb
  have hdep : ¬ LinearIndependent K (fun i => v (e i)) := by
    intro hli
    have := Module.Finite.span_of_finite (R := K) (Set.finite_range v)
    have hle : Submodule.span K (Set.range (fun i => v (e i))) ≤
        Submodule.span K (Set.range v) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    have hd := (Submodule.finrank_mono hle).trans hr
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hd
    exact (by decide : ¬ (3 : ℕ) ≤ 2) hd
  obtain ⟨c, hc, hnz⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hzero : ∃ i, c i = 0 := by
    by_contra h
    exact ht e (fun i => Units.mk0 (c i) (fun hi => h ⟨i, hi⟩)) hc
  have hnontriv : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
    obtain ⟨i, hi⟩ := hnz
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  -- Put the two remaining indices first. Nonvanishing rules out a singleton support.
  have finish (p : Equiv.Perm (Fin 4)) (a b : K) (hab : a ≠ 0 ∨ b ≠ 0)
      (hrel : a • v (p 0) + b • v (p 1) = 0) :
      v (p 0) + v (p 1) = 0 ∧ v (p 2) + v (p 3) = 0 := by
    have ha : a ≠ 0 := by
      intro ha
      have hb : b = 0 := (smul_eq_zero_iff_left (hne (p 1))).mp (by simpa [ha] using hrel)
      exact hab.elim (fun h => h ha) (fun h => h hb)
    have hb : b ≠ 0 := by
      intro hb
      exact ha ((smul_eq_zero_iff_left (hne (p 0))).mp (by simpa [hb] using hrel))
    let r : Kˣ := Units.mk0 (-(a⁻¹ * b)) (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb))
    have hv : v (p 0) = (r : K) • v (p 1) := by
      have h := congrArg (fun x : V => a⁻¹ • x) hrel
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] at h
      change v (p 0) = (-(a⁻¹ * b)) • v (p 1)
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    have hsum : v (p 0) + v (p 1) + v (p 2) + v (p 3) = 0 := by
      rw [← Fin.sum_univ_four (fun i => v (p i)),
        Fintype.sum_bijective p p.bijective (fun i => v (p i)) v (fun _ => rfl)]
      exact hs
    -- Substitution would give a full relation on the last three indices.
    have hr1 : (r : K) + 1 = 0 := by
      by_contra h
      apply ht ((Fin.succEmb 3).trans p.toEmbedding) ![Units.mk0 ((r : K) + 1) h, 1, 1]
      rw [Fin.sum_univ_three]
      change ((r : K) + 1) • v (p 1) + (1 : K) • v (p 2) + (1 : K) • v (p 3) = 0
      rwa [add_smul, one_smul, one_smul, one_smul, ← hv]
    have hpair : v (p 0) + v (p 1) = 0 := calc
      v (p 0) + v (p 1) = ((r : K) + 1) • v (p 1) := by rw [add_smul, one_smul, hv]
      _ = 0 := by rw [hr1, zero_smul]
    exact ⟨hpair, by simpa only [hpair, zero_add] using hsum⟩
  rw [Fin.sum_univ_three] at hc
  change c 0 • v 0 + c 1 • v 1 + c 2 • v 2 = 0 at hc
  obtain ⟨i, hi⟩ := hzero
  fin_cases i
  · change c 0 = 0 at hi
    refine ⟨Equiv.swap 0 2, finish _ (c 2) (c 1) ?_ ?_⟩
    · simpa [hi, or_comm] using hnontriv
    · change c 2 • v 2 + c 1 • v 1 = 0
      simpa [hi, add_comm] using hc
  · change c 1 = 0 at hi
    refine ⟨Equiv.swap 1 2, finish _ (c 0) (c 2) ?_ ?_⟩
    · simpa [hi] using hnontriv
    · change c 0 • v 0 + c 2 • v 2 = 0
      simpa [hi] using hc
  · change c 2 = 0 at hi
    refine ⟨Equiv.refl _, finish _ (c 0) (c 1) ?_ ?_⟩
    · simpa [hi] using hnontriv
    · simpa [hi] using hc

end AbcDConjecture.Plane
