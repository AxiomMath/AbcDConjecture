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
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Linear subspaces from cancelling blocks

An optional label separates the coordinates fixed at zero from the active blocks, each of
which has one scalar parameter. If the coefficients in every active block have vanishing
power sum, the whole subspace satisfies the homogeneous Fermat equation.
-/

public section

open scoped BigOperators

namespace AbcDConjecture.Green

variable {ι G R : Type*}

/-- The coordinates of label `g`, with `none` denoting the inactive coordinates. -/
@[expose] def blockFiber [Fintype ι] [DecidableEq G]
    (label : ι → Option G) (g : Option G) : Finset ι :=
  Finset.univ.filter fun i ↦ label i = g

@[simp] theorem mem_blockFiber [Fintype ι] [DecidableEq G]
    {label : ι → Option G} {g : Option G} {i : ι} :
    i ∈ blockFiber label g ↔ label i = g := by
  simp [blockFiber]

variable [CommSemiring R]

/-- Scale the coefficients of each active block by its parameter, and set inactive coordinates
to zero. -/
@[expose] def blockMap (label : ι → Option G) (c : ι → R) : (G → R) →ₗ[R] (ι → R) where
  toFun t i := match label i with
    | none => 0
    | some g => c i * t g
  map_add' t u := by
    funext i
    cases h : label i <;> simp [h, mul_add]
  map_smul' a t := by
    funext i
    cases h : label i <;> simp [h, smul_eq_mul, mul_left_comm]

@[simp] theorem blockMap_apply (label : ι → Option G) (c : ι → R) (t : G → R) (i : ι) :
    blockMap label c t i = match label i with
      | none => 0
      | some g => c i * t g := rfl

/-- The linear subspace parametrized by the active blocks. -/
@[expose]
def blockSubspace (label : ι → Option G) (c : ι → R) : Submodule R (ι → R) :=
  (blockMap label c).range

/-- Membership is equivalent to having a shared scalar on each active block and zero on all
inactive coordinates. -/
theorem mem_blockSubspace_iff {label : ι → Option G} {c x : ι → R} :
    x ∈ blockSubspace label c ↔ ∃ t : G → R,
      (∀ i, label i = none → x i = 0) ∧
      (∀ i g, label i = some g → x i = c i * t g) := by
  rw [blockSubspace, LinearMap.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, fun i hi ↦ by simp [hi], fun i g hi ↦ by simp [hi]⟩
  · rintro ⟨t, hnone, hsome⟩
    refine ⟨t, funext fun i ↦ ?_⟩
    cases h : label i with
    | none => simpa only [blockMap_apply, h] using (hnone i h).symm
    | some g => simpa only [blockMap_apply, h] using (hsome i g h).symm

/-- When each active block has at least two coordinates, the range has at most half the ambient
number of coordinates as its `finrank`. -/
theorem finrank_blockSubspace_le [StrongRankCondition R] [Fintype ι] [Finite G] [DecidableEq G]
    (label : ι → Option G) (c : ι → R)
    (hsize : ∀ g : G, 2 ≤ (blockFiber label (some g)).card) :
    Module.finrank R (blockSubspace label c) ≤ Fintype.card ι / 2 := by
  let _ := Fintype.ofFinite G
  have hcard : (∑ g : Option G, (blockFiber label g).card) = Fintype.card ι :=
    (Finset.card_eq_sum_card_fiberwise (f := label) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [Fintype.sum_option] at hcard
  have hdouble : Fintype.card G * 2 ≤ Fintype.card ι := calc
    _ = ∑ _g : G, (2 : ℕ) := by simp
    _ ≤ ∑ g : G, (blockFiber label (some g)).card := Finset.sum_le_sum fun g _ ↦ hsize g
    _ ≤ _ := hcard ▸ Nat.le_add_left _ _
  calc
    _ ≤ Module.finrank R (G → R) := (blockMap label c).finrank_range_le
    _ = Fintype.card G := Module.finrank_pi R
    _ ≤ _ := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 hdouble

/-- If each active block has zero coefficient power sum, every vector of the subspace lies on
the homogeneous Fermat locus of positive degree `d`. -/
theorem sum_pow_eq_zero_of_mem_blockSubspace [Fintype ι] [Finite G] [DecidableEq G]
    {label : ι → Option G} {c x : ι → R} {d : ℕ} (hd : 0 < d)
    (hsum : ∀ g : G, ∑ i ∈ blockFiber label (some g), c i ^ d = 0)
    (hx : x ∈ blockSubspace label c) : ∑ i, x i ^ d = 0 := by
  let _ := Fintype.ofFinite G
  obtain ⟨t, hnone, hsome⟩ := mem_blockSubspace_iff.mp hx
  rw [← Finset.sum_fiberwise Finset.univ label (fun i ↦ x i ^ d), Fintype.sum_option]
  change (∑ i ∈ blockFiber label none, x i ^ d) +
    (∑ g : G, ∑ i ∈ blockFiber label (some g), x i ^ d) = 0
  have hzero : (∑ i ∈ blockFiber label none, x i ^ d) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hnone i (mem_blockFiber.mp hi), zero_pow hd.ne']
  rw [hzero, zero_add]
  apply Finset.sum_eq_zero
  intro g _
  calc
    _ = ∑ i ∈ blockFiber label (some g), c i ^ d * t g ^ d := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsome i g (mem_blockFiber.mp hi), mul_pow]
    _ = 0 := by rw [← Finset.sum_mul, hsum g, zero_mul]

end AbcDConjecture.Green
