/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.ReducedDivisor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Cofinite

/-!
# Degree of a differential from fibre multiplicities

Fibre multiplicities, the generic fibre cardinality and the lower Hurwitz bound give a finitely
supported divisor of canonical degree at least `2g - 2`.
-/

public section

open Filter
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private theorem reducedFiber_le (M : Divisor k F) (hM : 0 ≤ M) :
    Finsupp.indicator M.support (fun _ _ ↦ (1 : ℤ)) ≤ M := by
  classical
  intro P
  rw [Finsupp.indicator_apply]
  split
  · have hP : 0 ≤ M P := hM P
    have hn := Finsupp.mem_support_iff.mp ‹P ∈ M.support›
    omega
  · exact hM P

private theorem eq_zero_of_deg_zero {D : Divisor k F} (hD : 0 ≤ D) (h : deg D = 0) : D = 0 := by
  ext P
  by_contra hn
  have hm := Finsupp.mem_support_iff.mpr hn
  rw [deg, Finsupp.liftAddHom_apply, Finsupp.sum] at h
  exact hn ((Finset.sum_eq_zero_iff_of_nonneg (fun Q _ ↦ hD Q)).mp h P hm)

/-- Form the divisor of `dt` from the effective fibre divisors of `t`. A fibre contributes its
multiplicity divisor minus its reduced divisor to the ramification sum; at infinity we also
subtract twice the polar divisor. Only the finitely many non-full fibres contribute to the sum. -/
private theorem exists_differentialDivisor_of_fibres
    (v : Place k F → Option k) (M : Option k → Divisor k F)
    (d : ℕ) (hM : ∀ a, 0 ≤ M a) (hsupp : ∀ a P, P ∈ (M a).support ↔ v P = a)
    (hdeg : ∀ a, deg (M a) = (d : ℤ))
    (hgen : ∀ᶠ a : k in cofinite, (M (some a)).support.card = d)
    (hh : ∃ s : Finset (Option k), 2 * (d : ℤ) + 2 * genus k F - 2 ≤
      ∑ a ∈ s, ((d : ℤ) - (M a).support.card)) :
    ∃ D : Divisor k F, (∀ P,
      D P = (v P).elim (-(M none P) - 1) (fun a ↦ M (some a) P - 1)) ∧
      2 * (genus k F : ℤ) - 2 ≤ deg D := by
  classical
  let loss (a : Option k) : Divisor k F := M a - Finsupp.indicator (M a).support (fun _ _ ↦ 1)
  have hnonneg (a) : 0 ≤ loss a := fun P ↦ sub_nonneg.mpr (reducedFiber_le _ (hM a) P)
  have hloss (a) : deg (loss a) = (d : ℤ) - (M a).support.card := by
    simp [loss, hdeg]
  obtain ⟨s, hs⟩ := hh
  have hbad : Set.Finite {a : k | (M (some a)).support.card ≠ d} := hgen
  let S : Finset (Option k) := insert none (s ∪ hbad.toFinset.image some)
  have hout (a : Option k) (ha : a ∉ S) : loss a = 0 := by
    apply eq_zero_of_deg_zero (hnonneg a)
    rcases a with _ | a
    · exact (ha (Finset.mem_insert_self ..)).elim
    · have hd : (M (some a)).support.card = d := by
        by_contra h
        exact ha (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem some (hbad.mem_toFinset.mpr h))))
      simp [hloss, hd]
  have happ (P : Place k F) (a : Option k) (h : v P ≠ a) : loss a P = 0 := by
    have hn : P ∉ (M a).support := fun hm ↦ h ((hsupp a P).mp hm)
    have hz := Finsupp.notMem_support_iff.mp hn
    simp [loss, Finsupp.indicator_apply, hn, hz]
  let R : Divisor k F := ∑ a ∈ S, loss a
  refine ⟨R - 2 • M none, ?_, ?_⟩
  · intro P
    have hr : R P = loss (v P) P := by
      rw [show R P = ∑ a ∈ S, loss a P from Finsupp.finsetSum_apply _ _ _]
      exact Finset.sum_eq_single _ (fun a _ h ↦ happ P a h.symm) (fun h ↦ by rw [hout _ h]; rfl)
    have hr' : R P = M (v P) P - 1 := by
      simp [hr, loss, Finsupp.indicator_apply, (hsupp (v P) P).mpr rfl]
    change R P - (2 : ℕ) • M none P = _
    rw [hr']
    cases h : v P with
    | none => simp; ring
    | some a =>
      have hz : M none P = 0 := Finsupp.notMem_support_iff.mp (by simp [hsupp, h])
      simp [hz]
  · have hs' : ∑ a ∈ s, deg (loss a) ≤ ∑ a ∈ S, deg (loss a) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
        (fun a _ _ ↦ deg_nonneg (hnonneg a))
    simp only [hloss] at hs'
    simp only [map_sub, map_add, hdeg, R, map_sum, hloss, two_nsmul]
    linarith only [hs.trans hs']

/-- The coefficients of `div(dt)` have finite support and give a divisor of degree at least
`2g - 2`, by the lower Hurwitz bound. -/
theorem exists_differentialDivisor [FunctionFieldTheory.{u, v} k] [IsCurve k F]
    {t : F} (ht : Nonconstant k t) :
    ∃ D : Divisor k F, (∀ P, D P = (P.value t).elim (P.ord t - 1)
      (fun a ↦ P.ord (t - algebraMap k F a) - 1)) ∧
      2 * (genus k F : ℤ) - 2 ≤ deg D := by
  have hcard (a : Option k) : (fiberDiv t a).support.card = (fiber t a).ncard := by
    rw [← ht.fiberDiv_support a, Set.ncard_coe_finset]
  have hgen : ∀ᶠ a : k in cofinite, (fiberDiv t (some a)).support.card = fdeg (k := k) t := by
    simpa only [hcard] using (generic_fiber ht)
  have hH := hurwitz ht
  simp_rw [← hcard] at hH
  obtain ⟨D, hD, hdeg⟩ := exists_differentialDivisor_of_fibres (fun P ↦ P.value t)
    (fiberDiv t) (fdeg (k := k) t) (fiberDiv_nonneg t)
    (fun a P ↦ by
      change P ∈ ((fiberDiv t a).support : Set _) ↔ _
      rw [ht.fiberDiv_support a]
      rfl) (deg_fiberDiv t) hgen hH
  refine ⟨D, fun P ↦ ?_, hdeg⟩
  rw [hD]
  cases hv : P.value t with
  | none =>
    have ho := (P.value_eq_none_iff.mp hv)
    have he : fiberDiv t none P = -P.ord t := poles_apply_of_neg ho
    simp [he]
  | some a =>
    have ho : P.ord (t - algebraMap k F a) > 0 :=
      (P.van_iff (ht.sub_algebraMap a).ne_zero).mp (P.value_eq_iff_van.mp hv)
    have he : fiberDiv t (some a) P = P.ord (t - algebraMap k F a) := by
      rw [fiberDiv, poles_apply, P.ord_inv, neg_neg, max_eq_left ho.le]
    simp [he]

end AbcDConjecture.Plane
