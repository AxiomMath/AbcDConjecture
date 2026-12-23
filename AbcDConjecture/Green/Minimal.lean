/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Pairwise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Basic.Unique
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Minimal linear dependences among coordinate powers

A dependent family of nonzero, pairwise nonproportional vectors has a smallest dependent
subfamily of at least three vectors. For coordinate powers we divide the relation by its
last term, preserving independence of the other terms.
-/

public section

open scoped BigOperators

namespace AbcDConjecture.Green

variable {C K V ι : Type*} [Field C]

/-- A finite, dependent family of nonzero, pairwise nonproportional vectors admits a relation
on at least three indices, with all coefficients nonzero and the last term redundant. -/
theorem exists_minimal_dependence [AddCommGroup V] [Module C V] [Finite ι] {v : ι → V}
    (hv : ∀ i, v i ≠ 0)
    (hpair : ∀ ⦃i j⦄, i ≠ j → ∀ a : Cˣ, (a : C) • v j ≠ v i)
    (hdep : ¬ LinearIndependent C v) :
    ∃ (m : ℕ) (_ : 2 ≤ m) (e : Fin (m + 1) ↪ ι) (a : Fin (m + 1) → C),
      (∀ j, a j ≠ 0) ∧ (∑ j, a j • v (e j)) = 0 ∧
      LinearIndependent C (fun j : Fin m ↦ v (e j.castSucc)) := by
  classical
  let := Fintype.ofFinite ι
  have hex : ∃ q : ℕ, ∃ e : Fin q ↪ ι, ¬ LinearIndependent C (fun j ↦ v (e j)) := by
    let f := (Fintype.equivFin ι).symm
    exact ⟨_, f.toEmbedding, fun h ↦ hdep ((linearIndependent_equiv f).mp h)⟩
  obtain ⟨q, ⟨e, he⟩, hmin⟩ := Nat.findX hex
  -- The smallest dependent arity cannot be zero, one, or two.
  rcases q with _ | _ | _ | m
  · exact (he linearIndependent_empty_type).elim
  · exact (he ((linearIndependent_unique_iff (ι := Fin 1)).mpr (hv _))).elim
  · apply (he (linearIndependent_fin2.mpr ⟨hv _, ?_⟩)).elim
    intro c hc
    by_cases hcz : c = 0
    · exact hv _ (by simpa [hcz] using hc.symm)
    · exact hpair (e.injective.ne (by decide : (0 : Fin 2) ≠ 1)) (Units.mk0 c hcz) hc
  · have hsmall (f : Fin (m + 2) ↪ ι) : LinearIndependent C (fun j ↦ v (f j)) := by
      by_contra h
      exact hmin _ (Nat.lt_succ_self _) ⟨f, h⟩
    obtain ⟨a, hsum, j, hj⟩ := Fintype.not_linearIndependent_iff.mp he
    refine ⟨m + 2, Nat.le_add_left _ _, e, a, ?_, hsum, hsmall (Fin.castSuccEmb.trans e)⟩
    intro i hi
    -- A zero coefficient would give a relation after deleting its index.
    have hz : (∑ k : Fin (m + 2), a (i.succAbove k) • v (e (i.succAbove k))) = 0 := by
      simpa only [Fin.sum_univ_succAbove (fun k ↦ a k • v (e k)) i, hi, zero_smul, zero_add]
        using hsum
    have ha := Fintype.linearIndependent_iff.mp (hsmall (i.succAboveEmb.trans e))
      (fun k ↦ a (i.succAbove k)) hz
    exact hj (Fin.succAboveCases (α := fun k ↦ a k = 0) i hi ha j)

variable [Field K] [Algebra C K]

/-- Divide a relation among powers by its last term. The normalized terms are nonzero, sum to
zero, end in `1`, and stay independent when the last term is omitted. The coefficients of the
normalized powers are `a j / a (Fin.last m)`. -/
theorem normalize_pow_dependence {m d : ℕ} {h : Fin (m + 1) → K}
    {a : Fin (m + 1) → C} (hh : ∀ j, h j ^ d ≠ 0) (ha : ∀ j, a j ≠ 0)
    (hsum : (∑ j, a j • h j ^ d) = 0)
    (hind : LinearIndependent C (fun j : Fin m ↦ h j.castSucc ^ d)) :
    let y (j : Fin (m + 1)) := (a j • h j ^ d) / (a (Fin.last m) • h (Fin.last m) ^ d)
    (∑ j, y j) = 0 ∧ y (Fin.last m) = 1 ∧ (∀ j, y j ≠ 0) ∧
      LinearIndependent C (fun j : Fin m ↦ y j.castSucc) ∧
      ∀ j, y j = (a j / a (Fin.last m)) • (h j / h (Fin.last m)) ^ d := by
  let t : K := a (Fin.last m) • h (Fin.last m) ^ d
  have ht : t ≠ 0 := smul_ne_zero (ha _) (hh _)
  change (∑ j, (a j • h j ^ d) / t) = 0 ∧ t / t = 1 ∧
    (∀ j, (a j • h j ^ d) / t ≠ 0) ∧
    LinearIndependent C (fun j : Fin m ↦ (a j.castSucc • h j.castSucc ^ d) / t) ∧ _
  refine ⟨by rw [← Finset.sum_div, hsum, zero_div], div_self ht,
    fun j ↦ div_ne_zero (smul_ne_zero (ha j) (hh j)) ht, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun b hb i ↦ ?_
    simp only [← smul_div_assoc, ← mul_smul, ← Finset.sum_div] at hb
    have hz := Fintype.linearIndependent_iff.mp hind (fun j ↦ b j * a j.castSucc)
      ((div_eq_zero_iff.mp hb).resolve_right ht) i
    exact (mul_eq_zero.mp hz).resolve_right (ha _)
  · intro j
    simp only [Algebra.smul_def, map_div₀, div_pow, div_mul_div_comm]

/-- Excluding normalized circuits of at least three nonzero powers makes every nonzero,
nonproportional subfamily of the tuple linearly independent. The conclusion is the independence
hypothesis used in the partition into proportionality classes. -/
theorem linearIndependent_pow_subfamily_of_no_circuits {h : ι → K} {d : ℕ}
    (hd : 0 < d)
    (hno : ∀ (m : ℕ), 2 ≤ m → ∀ (e : Fin (m + 1) ↪ ι), (∀ j, h (e j) ≠ 0) →
      ∀ (c : Fin (m + 1) → C), (∀ j, c j ≠ 0) →
      let y (j : Fin (m + 1)) := c j • (h (e j) / h (e (Fin.last m))) ^ d
      (∑ j, y j) = 0 → y (Fin.last m) = 1 →
        LinearIndependent C (fun j : Fin m ↦ y j.castSucc) → False) :
    ∀ s : Finset ι, (∀ i ∈ s, h i ^ d ≠ 0) →
      (s : Set ι).Pairwise (fun i j ↦ ¬ ∃ a : C, a ≠ 0 ∧ h i ^ d = a • h j ^ d) →
      LinearIndependent C (fun i : s ↦ h i ^ d) := by
  intro s hs hpair
  by_contra hdep
  obtain ⟨m, hm, e, a, ha, hsum, hind⟩ := exists_minimal_dependence
    (fun i : s ↦ hs i i.property) (fun i j hij u hu ↦
      hpair i.property j.property (fun h ↦ hij (Subtype.ext h)) ⟨u, u.ne_zero, hu.symm⟩) hdep
  let f : Fin (m + 1) ↪ ι := e.trans (Function.Embedding.subtype _)
  have hp (j : Fin (m + 1)) : h (f j) ^ d ≠ 0 := hs (f j) (e j).property
  have hn (j : Fin (m + 1)) : h (f j) ≠ 0 := ne_zero_pow hd.ne' (hp j)
  obtain ⟨hy, hy_last, _, hy_ind, hr⟩ := normalize_pow_dependence hp ha hsum hind
  exact hno m hm f hn (fun j ↦ a j / a (Fin.last m))
    (fun j ↦ div_ne_zero (ha j) (ha _)) (by simpa only [hr] using hy)
    (by simpa only [hr] using hy_last) (by simpa only [hr] using hy_ind)

end AbcDConjecture.Green
