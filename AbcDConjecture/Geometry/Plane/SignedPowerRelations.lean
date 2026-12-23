/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Logic.Equiv.Defs
import AbcDConjecture.Geometry.Plane.Cancellation
import AbcDConjecture.Geometry.Plane.Projection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Function.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.FinCases

/-! # Relations among the coordinates of a signed Fermat tuple -/

public section

open scoped BigOperators
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture

/-- If the chart ratios generate a curve field, at least one is nonconstant. -/
theorem exists_nonconstant_of_adjoin_range {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    [IsCurve K F] {x : ι → F} (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    ∃ j, Nonconstant K (x j) := by
  by_contra! h
  have hb : IntermediateField.adjoin K (Set.range x) = ⊥ := by
    apply IntermediateField.adjoin_eq_bot_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.mem_bot.mpr (not_not.mp (h i))
  obtain ⟨t, ht, _⟩ := IsCurve.exists_nonconstant_finite (k := K) (F := F)
  exact ht (IntermediateField.mem_bot.mp (show t ∈ (⊥ : IntermediateField K F) by
    rw [← hb, hgen]; trivial))

private theorem exists_missing_index (p : Fin 3 ↪ Fin 4) : ∃ l, ∀ i, p i ≠ l := by
  have hns : ¬ Function.Surjective p := by
    intro hp
    have hcard := Fintype.card_le_of_surjective p hp
    simp at hcard
  simpa only [Function.Surjective, not_forall, not_exists] using hns

/-- If every ternary solution of degree `n` is projectively constant, a projectively
nonconstant four-coordinate solution has no zero entry or full ternary relation. -/
theorem four_nonzero_and_triple_obstruction {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] {n : ℕ} (hn : 0 < n)
    (hternary : ∀ (b : Fin 3 → Kˣ) (y : Fin 3 → F),
      (∑ i, algebraMap K F (b i : K) * y i ^ n = 0) →
      ∀ i j, y j ≠ 0 → ¬ Nonconstant K (y i / y j))
    (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0)
    (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j)) :
    (∀ i, x i ≠ 0) ∧ ∀ (p : Fin 3 ↪ Fin 4) (b : Fin 3 → Kˣ),
      ∑ i, algebraMap K F (b i : K) * x (p i) ^ n ≠ 0 := by
  suffices htr : ∀ (p : Fin 3 ↪ Fin 4) (b : Fin 3 → Kˣ),
      ∑ i, algebraMap K F (b i : K) * x (p i) ^ n ≠ 0 by
    refine ⟨fun l hl ↦ htr l.succAboveEmb (a ∘ l.succAboveEmb) ?_, htr⟩
    rw [Fin.sum_univ_succAbove _ l] at hs
    simpa [hl, zero_pow hn.ne'] using hs
  intro p b
  classical
  obtain ⟨l, hl⟩ := exists_missing_index p
  have hpre (i : Fin 3) : ∃ j, l.succAbove j = p i :=
    Fin.exists_succAbove_eq_iff.mpr (hl i)
  choose q hq using hpre
  have hqi : Function.Injective q := fun i j hij ↦ p.injective <| by
    rw [← hq i, ← hq j, hij]
  have hps (i : Fin 4) (hi : i ≠ l) : ∃ j, p j = i := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi
    obtain ⟨s, rfl⟩ := hqi.bijective_of_finite.surjective j
    exact ⟨s, (hq s).symm⟩
  obtain ⟨i, j, hi, hj, hj0, hij⟩ :=
    Plane.projection_nonconstant hn a x hs hnc l
  obtain ⟨i', rfl⟩ := hps i hi
  obtain ⟨j', rfl⟩ := hps j hj
  intro ht
  exact hternary b (fun i ↦ x (p i)) ht i' j' hj0 hij

/-- A cancelling pair of signed powers consists of proportional coordinates. -/
theorem proportional_of_cancel {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] {n : ℕ} (hn : 0 < n) (a b : Kˣ) {x y : F} (hy : y ≠ 0)
    (h : algebraMap K F (a : K) * x ^ n + algebraMap K F (b : K) * y ^ n = 0) :
    ∃ c : K, c • y = x := by
  have ha : algebraMap K F (a : K) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero a)
  have hp : (x / y) ^ n = algebraMap K F (-(b : K) / (a : K)) := by
    rw [div_pow, map_div₀, map_neg, div_eq_div_iff (pow_ne_zero _ hy) ha, neg_mul,
      mul_comm (x ^ n)]
    exact eq_neg_iff_add_eq_zero.mpr h
  have hInt : IsIntegral K (x / y) := by
    apply IsIntegral.of_pow hn
    rw [hp]
    exact isIntegral_algebraMap
  obtain ⟨c, hc⟩ := hInt.mem_range_algebraMap_of_minpoly_splits (K := K)
    (IsAlgClosed.splits _)
  exact ⟨c, by rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hy]⟩

/-- Two proportional pairs span a two-dimensional space if some projective ratio is
nonconstant. -/
theorem finrank_eq_two_of_proportional_pairs {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : Fin 4 → F) (p : Equiv.Perm (Fin 4)) {c d : K}
    (hc : c • x (p 1) = x (p 0)) (hd : d • x (p 3) = x (p 2))
    (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j)) :
    Module.finrank K (Submodule.span K (Set.range x)) = 2 := by
  let y : Fin 2 → F := ![x (p 1), x (p 3)]
  have h₁ : x (p 1) ∈ Submodule.span K (Set.range y) :=
    Submodule.mem_span_of_mem ⟨0, rfl⟩
  have h₃ : x (p 3) ∈ Submodule.span K (Set.range y) :=
    Submodule.mem_span_of_mem ⟨1, rfl⟩
  have hle : Submodule.span K (Set.range x) ≤ Submodule.span K (Set.range y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, rfl⟩ := p.surjective j
    fin_cases l
    · exact hc ▸ Submodule.smul_mem _ c h₁
    · exact h₁
    · exact hd ▸ Submodule.smul_mem _ d h₃
    · exact h₃
  apply le_antisymm
  · let _ := Module.Finite.span_of_finite K (Set.finite_range y)
    exact (Submodule.finrank_mono hle).trans (finrank_range_le_card y)
  · obtain ⟨i, j, hj, hij⟩ := hnc
    have hli : LinearIndependent K ![x i, x j] := by
      apply linearIndependent_fin2.mpr
      refine ⟨hj, fun b hb ↦ hij ⟨b, ?_⟩⟩
      exact (eq_div_iff hj).mpr (by simpa [Algebra.smul_def] using hb)
    have hsub : Submodule.span K (Set.range ![x i, x j]) ≤
        Submodule.span K (Set.range x) := by
      apply Submodule.span_mono
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
    let _ := Module.Finite.span_of_finite K (Set.finite_range x)
    simpa [finrank_span_eq_card hli] using Submodule.finrank_mono hsub

/-- With rank at most two and no ternary relations, the coordinates come in two
proportional pairs whose signed powers cancel. -/
theorem cancelling_pairs_of_four_power_rank_le_two {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] {n : ℕ} (hn : 0 < n) (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    (hx : ∀ i, x i ≠ 0) (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j))
    (htr : ∀ (p : Fin 3 ↪ Fin 4) (b : Fin 3 → Kˣ),
      ∑ i, algebraMap K F (b i : K) * x (p i) ^ n ≠ 0) :
    let v := fun i ↦ algebraMap K F (a i : K) * x i ^ n
    (∑ i, v i) = 0 → Module.finrank K (Submodule.span K (Set.range v)) ≤ 2 →
    Module.finrank K (Submodule.span K (Set.range x)) = 2 ∧
      ∃ p : Equiv.Perm (Fin 4), v (p 0) + v (p 1) = 0 ∧ v (p 2) + v (p 3) = 0 ∧
        ∃ c d : K, c • x (p 1) = x (p 0) ∧ d • x (p 3) = x (p 2) := by
  intro v hs hr
  have ht (p : Fin 3 ↪ Fin 4) (c : Fin 3 → Kˣ) :
      ∑ i, (c i : K) • v (p i) ≠ 0 := by
    simpa [v, Algebra.smul_def, map_mul, mul_assoc] using htr p (fun i ↦ c i * a (p i))
  obtain ⟨p, hp₁, hp₂⟩ := Plane.cancellation_of_rank_le_two v
    (fun i ↦ mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero (a i))) (pow_ne_zero _ (hx i)))
    hs hr ht
  obtain ⟨c, hc⟩ := proportional_of_cancel hn (a (p 0)) (a (p 1)) (hx (p 1)) hp₁
  obtain ⟨d, hd⟩ := proportional_of_cancel hn (a (p 2)) (a (p 3)) (hx (p 3)) hp₂
  exact ⟨finrank_eq_two_of_proportional_pairs x p hc hd hnc, p, hp₁, hp₂, c, d, hc, hd⟩

namespace Plane

/-- A tuple of `m + 1` vectors summing to zero spans a space of dimension at most `m`. -/
theorem finrank_span_le_of_sum_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (u : Fin (m + 1) → V) (hsum : ∑ i, u i = 0) :
    Module.finrank K (Submodule.span K (Set.range u)) ≤ m := by
  -- The last entry belongs to the span of the first `m`.
  let v (i : Fin m) := u i.castSucc
  have hfirst (i : Fin m) : v i ∈ Submodule.span K (Set.range v) :=
    Submodule.subset_span ⟨i, rfl⟩
  have hspan : Submodule.span K (Set.range u) = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last =>
        have hlast : u (Fin.last m) = -(∑ j, v j) :=
          add_eq_zero_iff_eq_neg'.mp ((Fin.sum_univ_castSucc u) ▸ hsum)
        rw [hlast]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ hfirst j)
      | cast j => exact hfirst j
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, rfl⟩
  rw [hspan]
  simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := K) v)

/-- A projectively nonconstant Fermat tuple whose signed powers have rank at most two
has a zero coordinate, a full relation on the three coordinates complementary to some
index, or two cancelling pairs with proportional coordinates. No genus bound is needed. -/
theorem four_power_cases_of_rank_le_two {K F : Type*} [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] {n : ℕ} (hn : 0 < n) (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0)
    (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j)) :
    let y := fun i ↦ algebraMap K F (a i : K) * x i ^ n
    Module.finrank K (Submodule.span K (Set.range y)) ≤ 2 →
    (∃ l, x l = 0) ∨
      (∃ (l : Fin 4) (b : Fin 4 → Kˣ),
        ∑ i ∈ Finset.univ.erase l, algebraMap K F (b i : K) * x i ^ n = 0) ∨
      (Module.finrank K (Submodule.span K (Set.range x)) = 2 ∧
        ∃ p : Equiv.Perm (Fin 4), y (p 0) + y (p 1) = 0 ∧ y (p 2) + y (p 3) = 0 ∧
          ∃ c d : K, c • x (p 1) = x (p 0) ∧ d • x (p 3) = x (p 2)) := by
  classical
  intro y hr
  by_cases hzero : ∃ l, x l = 0
  · exact Or.inl hzero
  have hx (l : Fin 4) : x l ≠ 0 := fun hl ↦ hzero ⟨l, hl⟩
  by_cases hrel : ∃ (p : Fin 3 ↪ Fin 4) (b : Fin 3 → Kˣ),
      ∑ i, algebraMap K F (b i : K) * x (p i) ^ n = 0
  · obtain ⟨p, b, hb⟩ := hrel
    obtain ⟨l, hl⟩ := exists_missing_index p
    have hmap : Finset.univ.map p = Finset.univ.erase l := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact Finset.mem_erase.mpr ⟨hl j, Finset.mem_univ _⟩
      · simp
    refine Or.inr (Or.inl ⟨l, b ∘ Function.invFun p, ?_⟩)
    rw [← hmap, Finset.sum_map]
    have hinv (i : Fin 3) : Function.invFun p (p i) = i :=
      Function.leftInverse_invFun p.injective i
    simpa only [Function.comp_apply, hinv] using hb
  · refine Or.inr (Or.inr (cancelling_pairs_of_four_power_rank_le_two hn a x hx hnc ?_ hs hr))
    exact fun p b h ↦ hrel ⟨p, b, h⟩

end Plane
end AbcDConjecture
