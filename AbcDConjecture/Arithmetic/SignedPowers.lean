/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.LargeExponents
import AbcDConjecture.Arithmetic.ProjectiveLifts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-! # Finiteness of signed-power solutions from radical and projective bounds -/

open UniqueFactorizationMonoid (radical)
open scoped BigOperators

namespace AbcDConjecture.Arithmetic

/-- A four-term radical bound with exponent `3 + 1/4` and projective finiteness for
`9 ≤ k < 14` imply finiteness of primitive solutions to `x^k + y^k ± z^k = w^k` for `k ≥ 9`
with nonzero coordinates and no vanishing proper subsum. -/
public theorem finite_fourTerm_signedPowers_of_bounds {C : ℝ}
    (hbound : ∀ y : Fin 4 → ℤ, IsPrimitiveRelation Finset.univ y →
      NoVanishingSubsum Finset.univ y → (Finset.univ.sup fun i ↦ (y i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (y i).natAbs) : ℕ) : ℝ) ^ ((3 : ℝ) + 1 / 4))
    (hfixed : ∀ k : ℕ, 9 ≤ k → k < 14 → ∀ e : Fin 4 → ℤˣ,
      {p : Projectivization ℚ (Fin 4 → ℚ) |
        ∃ (x : Fin 4 → ℚ) (hx : x ≠ 0), Projectivization.mk ℚ x hx = p ∧
          let u : Fin 4 → ℚ := fun i ↦ ((e i : ℤ) : ℚ) * x i ^ k
          (∑ i, u i) = 0 ∧ ∀ i j, i ≠ j → u i + u j ≠ 0}.Finite) :
    {p : (Fin 4 → ℤ) × ℕ | 9 ≤ p.2 ∧ (∀ i, p.1 i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : ℤˣ,
        p.1 0 ^ p.2 + p.1 1 ^ p.2 + (e : ℤ) * p.1 2 ^ p.2 = p.1 3 ^ p.2 ∧
        NoVanishingSubsum Finset.univ ![p.1 0 ^ p.2, p.1 1 ^ p.2, (e : ℤ) * p.1 2 ^ p.2,
          -(p.1 3 ^ p.2)]}.Finite := by
  classical
  let signs (e : ℤˣ) : Fin 4 → ℤˣ := ![1, 1, e, -1]
  let S (k : ℕ) (e : ℤˣ) : Set (Projectivization ℚ (Fin 4 → ℚ)) :=
    {p | ∃ (v : Fin 4 → ℚ) (hv : v ≠ 0), Projectivization.mk ℚ v hv = p ∧
      let u : Fin 4 → ℚ := fun i ↦ ((signs e i : ℤ) : ℚ) * v i ^ k
      (∑ i, u i) = 0 ∧ ∀ i j, i ≠ j → u i + u j ≠ 0}
  let lifts (k : ℕ) (e : ℤˣ) : Set (Fin 4 → ℤ) :=
    {x | Finset.univ.gcd (fun i ↦ (x i).natAbs) = 1 ∧
      ∃ hv, Projectivization.mk ℚ (fun i ↦ (x i : ℚ)) hv ∈ S k e}
  have hsmall : (⋃ k ∈ Set.Ico (9 : ℕ) 14, ⋃ e : ℤˣ,
      (fun x ↦ (x, k)) '' lifts k e).Finite := by
    refine (Set.finite_Ico 9 14).biUnion fun k hk ↦ Set.finite_iUnion fun e ↦ ?_
    exact (finite_primitive_projective_lifts (S k e) (hfixed k hk.1 hk.2 (signs e))).image _
  have hlarge := finite_signedPowers_of_radical_bound (m := 4) (L := 14)
    (by decide) (by norm_num : (0 : ℝ) ≤ 3 + 1 / 4) (by norm_num) hbound
  refine (hlarge.union hsmall).subset ?_
  rintro ⟨x, k⟩ ⟨hk, hx, hg, e, heq, hsub⟩
  let u (i : Fin 4) : ℤ := (signs e i : ℤ) * x i ^ k
  have hu : u = ![x 0 ^ k, x 1 ^ k, (e : ℤ) * x 2 ^ k, -(x 3 ^ k)] := by
    funext i
    fin_cases i <;> simp [u, signs]
  have hsum : (∑ i, u i) = 0 := by
    rw [Fin.sum_univ_four, hu]
    simp [heq]
  have hsub' : NoVanishingSubsum Finset.univ u := hu ▸ hsub
  by_cases hcut : 14 ≤ k
  · exact Or.inl ⟨hcut, hx, hg, signs e, hsum, hsub'⟩
  · apply Or.inr
    simp only [Set.mem_iUnion]
    refine ⟨k, ⟨hk, lt_of_not_ge hcut⟩, e, x, ⟨hg, ?_⟩, rfl⟩
    let v (i : Fin 4) : ℚ := (x i : ℚ)
    have hv : v ≠ 0 := by
      intro h
      exact hx 0 (by simpa [v] using congrFun h 0)
    refine ⟨hv, v, hv, rfl, ?_⟩
    have hcast (i : Fin 4) : ((signs e i : ℤ) : ℚ) * v i ^ k = (u i : ℚ) := by
      simp [u, v]
    simp only [hcast, ← Int.cast_sum, ← Int.cast_add, ne_eq, Int.cast_eq_zero]
    refine ⟨hsum, fun i j hij ↦ ?_⟩
    have hproper : ({i, j} : Finset (Fin 4)) ⊂ Finset.univ := by
      refine ssubset_of_subset_of_ne (Finset.subset_univ _) fun h ↦ ?_
      simpa [hij] using congrArg Finset.card h
    simpa only [Finset.sum_pair hij] using hsub' {i, j} (by simp) hproper

end AbcDConjecture.Arithmetic
