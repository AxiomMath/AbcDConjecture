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
public import AbcDConjecture.Geometry.LogDet.Relation
public import AbcDConjecture.Geometry.LogDet.Rows
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Derivation.Basic
import AbcDConjecture.Geometry.LogDet.Growth
import AbcDConjecture.Geometry.LogDet.RelationRank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Finiteness.Defs

/-! # An adapted determinant with small total differential order -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

/-- The span of the generators with weight at most `l`. -/
private def weightedSpan {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : I → V) (weight : I → ℕ) (l : ℕ) : Submodule K V :=
  Submodule.span K {z | ∃ i, weight i ≤ l ∧ v i = z}

/-- Pick a shortest generator outside the previous span at each step. The dimension bound
controls its weight, and a level below any chosen weight is already spanned by the
chosen generators of that level. -/
private theorem exists_greedy_prefix {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (v : I → V) (weight : I → ℕ) {d n : ℕ}
    (hRank : ∀ l, min n (d + l) ≤ Module.finrank K (weightedSpan (K := K) v weight l))
    (m : ℕ) (hm : m ≤ n) :
    ∃ f : Fin m → I, LinearIndependent K (v ∘ f) ∧
      (∀ l, (∀ i, weight (f i) ≤ l) ∨
        weightedSpan (K := K) v weight l ≤ weightedSpan (v ∘ f) (weight ∘ f) l) ∧
      (∀ i, weight (f i) ≤ i.val + 1 - d) ∧
      (∑ i, weight (f i)) ≤ (m + 1 - d).choose 2 := by
  classical
  induction m with
  | zero =>
    refine ⟨Fin.elim0, linearIndependent_empty_type, fun l => Or.inl (fun i => i.elim0),
      fun i => i.elim0, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨f, hf, hlevels, hweights, htotal⟩ := ih (by omega)
    let S := Submodule.span K (Set.range (v ∘ f))
    have hS : Module.finrank K S = m := by
      simpa only [S, Fintype.card_fin] using finrank_span_eq_card hf
    let P (l : ℕ) := ∃ i, weight i ≤ l ∧ v i ∉ S
    have hP : P (m + 1 - d) := by
      by_contra hn
      have hle : weightedSpan v weight (m + 1 - d) ≤ S := by
        apply Submodule.span_le.mpr
        rintro z ⟨i, hi, rfl⟩
        by_contra hz
        exact hn ⟨i, hi, hz⟩
      have h₁ := hRank (m + 1 - d)
      have h₂ := Submodule.finrank_mono hle
      omega
    have hex : ∃ l, P l := ⟨_, hP⟩
    obtain ⟨i, hi, hiS⟩ := Nat.find_spec hex
    have hiBound := hi.trans (Nat.find_min' hex hP)
    let g : Fin (m + 1) → I := Fin.snoc f i
    have hg_old (j : Fin m) : g j.castSucc = f j := Fin.snoc_castSucc _ _ _
    have hg_last : g (Fin.last m) = i := by simp [g]
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · have heq : v ∘ g = Fin.snoc (v ∘ f) (v i) := by
        funext j
        rcases Fin.eq_castSucc_or_eq_last j with ⟨a, rfl⟩ | rfl
        · simp [hg_old]
        · simp [hg_last]
      rw [heq]
      exact hf.finSnoc hiS
    · intro l
      have hle : weightedSpan (K := K) (v ∘ f) (weight ∘ f) l ≤
          weightedSpan (v ∘ g) (weight ∘ g) l := by
        apply Submodule.span_mono
        rintro z ⟨j, hj, rfl⟩
        exact ⟨j.castSucc, by simpa [hg_old] using hj, by simp [hg_old]⟩
      rcases hlevels l with hshort | hspan
      · by_cases hil : weight i ≤ l
        · left
          intro j
          rcases Fin.eq_castSucc_or_eq_last j with ⟨a, rfl⟩ | rfl
          · simpa only [hg_old] using hshort a
          · simpa only [hg_last] using hil
        · right
          have hprev : weightedSpan v weight l ≤ S := by
            apply Submodule.span_le.mpr
            rintro z ⟨j, hj, rfl⟩
            by_contra hjS
            have := Nat.find_min' hex (show P l from ⟨j, hj, hjS⟩)
            exact hil (hi.trans this)
          have hcovered : S ≤ weightedSpan (v ∘ f) (weight ∘ f) l := by
            apply Submodule.span_mono
            rintro z ⟨j, rfl⟩
            exact ⟨j, hshort j, rfl⟩
          exact hprev.trans (hcovered.trans hle)
      · exact Or.inr (hspan.trans hle)
    · intro j
      rcases Fin.eq_castSucc_or_eq_last j with ⟨a, rfl⟩ | rfl
      · simpa only [hg_old, Fin.val_castSucc] using hweights a
      · simpa only [hg_last, Fin.val_last] using hiBound
    · rw [Fin.sum_univ_castSucc]
      simp only [hg_old, hg_last]
      by_cases hz : m + 1 - d = 0
      · rw [hz, Nat.choose_zero_succ] at htotal
        omega
      · have hstep : m + 1 + 1 - d = (m + 1 - d) + 1 := by omega
        rw [hstep, Nat.choose_succ_succ, Nat.choose_one_right]
        exact (Nat.add_le_add htotal hiBound).trans_eq (Nat.add_comm _ _)

/-- Choose independent rows giving a basis at every stage of the filtration; the sum of
their orders is bounded by the triangular number of the dimension of the span. -/
theorem exists_adapted_rows {k K H : Type*} [Field k] [Field K]
    [Algebra k K] {n : ℕ} (x : Fin (n + 1) → K) (hx : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (hsub : NoVanishingSubsum Finset.univ x) (D : H → Derivation k K K)
    (hc : ∀ z : K, (∀ h, D h z = 0) → z ∈ Set.range (algebraMap k K))
    (hq : 2 ≤ Module.finrank k (Submodule.span k (Set.range x))) :
    let q := Module.finrank k (Submodule.span k (Set.range x))
    ∃ (c : Fin n → Fin (n + 1) → k) (w : Fin n → List H), (∀ a, c a ∈ relations k x) ∧
      LinearIndependent K (fun a ↦ row D x (c a) (w a)) ∧
      (∀ l, Submodule.span K {v | ∃ a, (w a).length ≤ l ∧ row D x (c a) (w a) = v} =
        filtration D x l) ∧
      1 ≤ ∑ a, (w a).length ∧ (∑ a, (w a).length) ≤ q.choose 2 ∧
      ∀ a, (w a).length ≤ q - 1 := by
  classical
  let q := Module.finrank k (Submodule.span k (Set.range x))
  change 2 ≤ q at hq
  obtain ⟨hzero, hsum, hgrowth⟩ := filtration_growth x hx hs hsub D hc
  let d := Module.finrank K (filtration D x 0)
  have hdq : d + q = n + 1 := by
    simpa only [d, hzero, q, Fintype.card_fin] using (relation_rank k x).1
  let A : (Fin (n + 1) → K) →ₗ[K] K :=
    Fintype.linearCombination K (fun _ => (1 : K))
  have hA (z : Fin (n + 1) → K) : A z = ∑ i, z i := by
    simp [A, Fintype.linearCombination_apply]
  have hsurj : Function.Surjective A := by
    intro z
    refine ⟨Pi.single 0 z, ?_⟩
    rw [hA, Fintype.sum_pi_single']
  have hker : Module.finrank K (LinearMap.ker A) = n := by
    have hr := LinearMap.finrank_range_add_finrank_ker A
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hr
    omega
  have hker_le (l : ℕ) : filtration D x l ≤ LinearMap.ker A := by
    intro z hz
    exact LinearMap.mem_ker.mpr ((hA z).trans (hsum l z hz))
  have hRank (l : ℕ) : min n (d + l) ≤ Module.finrank K (filtration D x l) := by
    induction l with
    | zero => simpa only [Nat.add_zero] using (min_le_right n d)
    | succ l ih =>
      by_cases hlt : Module.finrank K (filtration D x l) < n
      · have hstrict := hgrowth l (by simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hlt)
        have := Submodule.finrank_lt_finrank_of_lt hstrict
        omega
      · have hmono : filtration D x l ≤ filtration D x (l + 1) := by
          apply Submodule.span_mono
          rintro z ⟨c, hc', w, hw, rfl⟩
          exact ⟨c, hc', w, hw.trans (Nat.le_succ l), rfl⟩
        have := Submodule.finrank_mono hmono
        omega
  let I := {c : Fin (n + 1) → k // c ∈ relations k x} × List H
  let v (a : I) := row D x a.1.val a.2
  let weight (a : I) := a.2.length
  have hfil (l : ℕ) : weightedSpan v weight l = filtration D x l := by
    apply congrArg (Submodule.span K)
    ext z
    constructor
    · rintro ⟨⟨⟨c, hc'⟩, w⟩, hw, rfl⟩
      exact ⟨c, hc', w, hw, rfl⟩
    · rintro ⟨c, hc', w, hw, rfl⟩
      exact ⟨(⟨c, hc'⟩, w), hw, rfl⟩
  obtain ⟨f, hf, hlevels, hweights, htotal⟩ :=
    exists_greedy_prefix v weight (fun l => by rw [hfil]; exact hRank l) n le_rfl
  let S := Submodule.span K (Set.range (v ∘ f))
  have hS : Module.finrank K S = n := by
    simpa only [S, Fintype.card_fin] using finrank_span_eq_card hf
  have hS_le : S ≤ LinearMap.ker A := by
    apply Submodule.span_le.mpr
    rintro z ⟨a, rfl⟩
    exact hker_le (weight (f a)) (Submodule.subset_span
      ⟨(f a).1.val, (f a).1.property, (f a).2, le_rfl, rfl⟩)
  have hS_eq : S = LinearMap.ker A :=
    Submodule.eq_of_le_of_finrank_le hS_le (by rw [hS, hker])
  refine ⟨fun a => (f a).1.val, fun a => (f a).2, fun a => (f a).1.property, hf, ?_, ?_, ?_, ?_⟩
  · intro l
    change weightedSpan (v ∘ f) (weight ∘ f) l = filtration D x l
    rw [← hfil l]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro z ⟨a, ha, rfl⟩
      exact ⟨f a, ha, rfl⟩
    · rcases hlevels l with hshort | hspan
      · have hfull : S ≤ weightedSpan (v ∘ f) (weight ∘ f) l := by
          apply Submodule.span_mono
          rintro z ⟨a, rfl⟩
          exact ⟨a, hshort a, rfl⟩
        exact (hfil l).le.trans ((hker_le l).trans (hS_eq.ge.trans hfull))
      · exact hspan
  · change 1 ≤ ∑ a, weight (f a)
    by_contra! h
    have hzero' : ∑ a, weight (f a) = 0 := by omega
    have hshort (a : Fin n) : weight (f a) = 0 :=
      Finset.sum_eq_zero_iff.mp hzero' a (Finset.mem_univ a)
    have hle : S ≤ filtration D x 0 := by
      rw [← hfil]
      apply Submodule.span_le.mpr
      rintro z ⟨a, rfl⟩
      exact Submodule.subset_span ⟨f a, (hshort a).le, rfl⟩
    have := Submodule.finrank_mono hle
    change Module.finrank K S ≤ d at this
    omega
  · change (∑ a, weight (f a)) ≤ q.choose 2
    rwa [show n + 1 - d = q by omega] at htotal
  · intro a
    change weight (f a) ≤ q - 1
    have := hweights a
    have := a.isLt
    omega

end AbcDConjecture.LogDet
