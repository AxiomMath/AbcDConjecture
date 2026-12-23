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
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import AbcDConjecture.Geometry.LogDet.Discriminant
import AbcDConjecture.Geometry.LogDet.PoleBasis
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.AffineChart
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Hurwitz
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose

/-! # An upper degree bound for a nonzero rational differential -/

public section

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four
open scoped BigOperators Polynomial

section

universe u v

variable {k : Type u} {F : Type v} [Field k] [CharZero k] [IsAlgClosed k]
  [Field F] [Algebra k F] [IsCurve k F]

attribute [local instance] FunctionField.divisorTheory

private theorem value_eq_some_iff_order_pos {t : F} (ht : Nonconstant k t)
    (P : Place k F) (a : k) : P.value t = some a ↔ 0 < P.ord (t - algebraMap k F a) := by
  rw [P.value_eq_iff_van, P.van_iff (sub_ne_zero.mpr (ht.ne a))]

open Classical in
/-- The divisor of excess multiplicities in one finite fiber. -/
private theorem finite_fiber_excess {t : F} (ht : Nonconstant k t) (a : k) :
    ∃ R : Divisor k F, 0 ≤ R ∧
      (∀ P, R P = if P.value t = some a then P.ord (t - algebraMap k F a) - 1 else 0) ∧
      deg R = (fdeg (k := k) t : ℤ) - ((fiber t (some a)).ncard : ℤ) := by
  classical
  let E := fiberDiv t (some a)
  let R := E.mapRange (fun n : ℤ ↦ max (n - 1) 0) (by decide)
  have hE (P : Place k F) : E P = max (P.ord (t - algebraMap k F a)) 0 := by
    simp [E, fiberDiv, poles_apply]
  have hcard : (fiber t (some a)).ncard = E.support.card := by
    rw [← ht.fiberDiv_support, Set.ncard_coe_finset]
  refine ⟨R, fun P ↦ le_max_right .., fun P ↦ ?_, ?_⟩
  · rw [Finsupp.mapRange_apply, hE]
    by_cases h : P.value t = some a
    · rw [ite_eq_left h]
      have := (value_eq_some_iff_order_pos ht P a).mp h
      omega
    · rw [ite_eq_right h]
      have := mt (value_eq_some_iff_order_pos ht P a).mpr h
      omega
  · have hdegree : deg E = fdeg (k := k) t := deg_fiberDiv t (some a)
    rw [hcard, ← hdegree, deg_eq_sum R Finsupp.support_mapRange, deg_apply E,
      show (E.support.card : ℤ) = ∑ _P ∈ E.support, (1 : ℤ) by simp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [Finsupp.mapRange_apply, max_eq_left]
    have hpos : 0 < E P :=
      (fiberDiv_nonneg t (some a) P).lt_of_ne' (Finsupp.mem_support_iff.mp hP)
    omega

/-- The finite contribution to the differential divisor is supported over discriminant roots. -/
private theorem canonical_divisor_of_discriminant {t : F} (ht : Nonconstant k t)
    (hs : ∀ P : Place k F, poles (k := k) t P ≤ 1) (p : k[X])
    (hp : p.natDegree + 2 ≤ 2 * (fdeg (k := k) t + genus k F))
    (hm : ∀ a : k, fdeg (k := k) t - (fiber t (some a)).ncard ≤ p.rootMultiplicity a) :
    ∃ C : Divisor k F, deg C ≤ 2 * (genus k F : ℤ) - 2 ∧
      ∀ (P : Place k F) (u : F), P.ord u = 1 → ∀ D : Derivation k F F, D u = 1 →
        D t ≠ 0 ∧ P.ord (D t) = C P := by
  classical
  choose R hR hcoeff hdeg using fun a ↦ finite_fiber_excess ht a
  have hle (a : k) : deg (R a) ≤ (p.roots.count a : ℤ) := by
    have hcard := ht.ncard_fiber_le (some a)
    rw [hdeg, Polynomial.count_roots, ← Nat.cast_sub hcard]
    exact_mod_cast hm a
  let s := p.roots.toFinset
  have hzero (a : k) (ha : a ∉ s) : R a = 0 := by
    have hcount : p.roots.count a = 0 :=
      Multiset.count_eq_zero_of_notMem fun h ↦ ha (Multiset.mem_toFinset.mpr h)
    apply (deg_eq_zero_iff (hR a)).mp
    apply le_antisymm _ (deg_nonneg (hR a))
    simpa [hcount] using hle a
  -- Each simple pole contributes order `-2` to the differential.
  let C := (∑ a ∈ s, R a) - 2 • poles (k := k) t
  refine ⟨C, ?_, fun P u hu D hDu ↦ ?_⟩
  · have hsum : (∑ a ∈ s, deg (R a)) ≤ (p.natDegree : ℤ) := by
      calc
        _ ≤ ∑ a ∈ s, (p.roots.count a : ℤ) := Finset.sum_le_sum fun a _ ↦ hle a
        _ = p.roots.card := by rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq]
        _ ≤ _ := by exact_mod_cast p.card_roots'
    have hpi : (p.natDegree : ℤ) + 2 ≤ 2 * ((fdeg (k := k) t : ℤ) + genus k F) := by
      exact_mod_cast hp
    change deg (_ - (2 : ℕ) • _) ≤ _
    rw [map_sub, map_sum, map_nsmul, deg_poles, nsmul_eq_mul]
    omega
  · obtain ⟨D₀, _, huniq, _, hdiff⟩ := exists_uniformizer_derivation P u hu
    rw [← huniq D hDu] at hdiff
    have hC : C P = (∑ a ∈ s, R a P) - 2 * poles (k := k) t P := by
      simp [C, nsmul_eq_mul]
    by_cases hreg : P.Reg t
    · let a := P.res t
      have ha : P.value t = some a := P.value_eq_some hreg
      have he := (value_eq_some_iff_order_pos ht P a).mp ha
      have hsum : (∑ b ∈ s, R b P) = R a P := by
        apply Finset.sum_eq_single a
        · intro b _ hb
          rw [hcoeff, ha, ite_eq_right (fun h ↦ hb (Option.some.inj h).symm)]
        · intro ha'
          simp [hzero a ha']
      have hd : D (t - algebraMap k F a) = D t := by simp
      have h := hdiff _ he.ne'
      rw [hd] at h
      rw [hC, hsum, hcoeff, ite_eq_left ha, poles_apply_eq_zero.mpr hreg, mul_zero, sub_zero]
      exact h
    · have hneg : P.ord t < 0 := not_le.mp hreg
      have hP := hs P
      rw [poles_apply_of_neg hneg] at hP
      have hsum : (∑ a ∈ s, R a P) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        rw [hcoeff, P.value_eq_none_iff.mpr hneg, ite_eq_right (by simp)]
      have h := hdiff t hneg.ne
      rw [hC, hsum, poles_apply_of_neg hneg]
      exact ⟨h.1, by omega⟩

/-- The weighted pole basis supplies the discriminant estimates for a simple-pole parameter. -/
private theorem canonical_divisor_of_simple_poles {t : F} (ht : Nonconstant k t)
    (hs : ∀ P : Place k F, poles (k := k) t P ≤ 1) :
    ∃ C : Divisor k F, deg C ≤ 2 * (genus k F : ℤ) - 2 ∧
      ∀ (P : Place k F) (u : F), P.ord u = 1 → ∀ D : Derivation k F F, D u = 1 →
        D t ≠ 0 ∧ P.ord (D t) = C P := by
  classical
  obtain ⟨_, _, _, _, A, _, _, _, _, hA, _, _, _, hX⟩ := FunctionField.chart_full ht
  obtain ⟨b, w, hw, hwt⟩ := exists_pole_basis t ht hs A (fun _ ↦ hA.mem_iff_reg) hX
  obtain ⟨_, hp, hm⟩ := discriminant_bounds t ht hs A (fun _ ↦ hA.mem_iff_reg) hX rfl b w hw
  exact canonical_divisor_of_discriminant ht hs _ (by omega) hm

attribute [local instance] FunctionField.weakRR

/-- There is a nonconstant parameter whose differential divisor has degree at most `2g-2`.
The coefficient at a place is computed using any uniformizer and its ordinary derivative. -/
theorem exists_canonical_divisor (k F : Type*)
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] :
    ∃ (t : F) (C : Divisor k F), Transcendental k t ∧ deg C ≤ 2 * (genus k F : ℤ) - 2 ∧
      ∀ (P : Place k F) (u : F), P.ord u = 1 → ∀ D : Derivation k F F, D u = 1 →
        D t ≠ 0 ∧ P.ord (D t) = C P := by
  obtain ⟨x, hx⟩ := exists_nonconstant (k := k) F
  obtain ⟨a, _, hfull⟩ := FunctionField.exists_simple_pole_fiber hx
  let t := (x - algebraMap k F a)⁻¹
  have ht : Nonconstant k t := (hx.sub_algebraMap a).inv
  have hs : ∀ P : Place k F, poles (k := k) t P ≤ 1 :=
    (ht.ncard_fiber_eq_iff none).mp hfull
  obtain ⟨C, hdeg, hC⟩ := canonical_divisor_of_simple_poles ht hs
  exact ⟨t, C, ht.transcendental, hdeg, hC⟩

end

end AbcDConjecture.LogDet
