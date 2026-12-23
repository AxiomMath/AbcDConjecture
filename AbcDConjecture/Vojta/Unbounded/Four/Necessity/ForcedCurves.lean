/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightProperties
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.ClassificationStatement
public import AbcDConjecture.Vojta.Unbounded.Four.Necessity.ExcessStatement
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Equivalence
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Necessity.Dyadic
import AbcDConjecture.Vojta.Unbounded.Four.Necessity.LowGenusPoints
import AbcDConjecture.Vojta.Unbounded.Four.Necessity.UnboundedExcess
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

/-!
# Necessity for genus-zero and genus-one marked curves

For genus zero, a degree-one function covers two marks, and dyadic powers give the sequence
of points approaching the chosen origin. For genus one, a short Weierstrass chart gives the
opposite-point involution, and the dyadic doubling sequence stays in a fixed number field.
Both constructions give the input to `Necessity.Setup.excess`.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)

namespace Necessity

open Finsupp (single)
open LowGenus
open scoped IntermediateField

universe u v

open Classical in
private lemma pick_two {α : Type*} [Infinite α] (s : Finset α) :
    ∃ (A B O : α) (S : Finset α),
      A ≠ B ∧ O ≠ A ∧ O ≠ B ∧
      (S.Nonempty → O ∈ S) ∧ s ⊆ insert A (insert B S) ∧ S.card = s.card - 2 := by
  obtain ⟨t, hst, ht⟩ := Infinite.exists_superset_card_eq s (max s.card 2) (le_max_left ..)
  obtain ⟨A, u, hA, rfl, hu⟩ := Finset.card_eq_succ.mp
    (show t.card = s.card - 2 + 1 + 1 by omega)
  obtain ⟨B, S, hB, rfl, hS⟩ := Finset.card_eq_succ.mp hu
  simp only [Finset.mem_insert, not_or] at hA
  by_cases h : S.Nonempty
  · obtain ⟨O, hO⟩ := h
    exact ⟨A, B, O, S, hA.1, ne_of_mem_of_not_mem hO hA.2,
      ne_of_mem_of_not_mem hO hB, fun _ => hO, hst, hS⟩
  · obtain ⟨O, hO⟩ := Infinite.exists_notMem_finset {A, B}
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hO
    exact ⟨A, B, O, S, hA.1, hO.1, hO.2, fun h' => (h h').elim, hst, hS⟩

private lemma principal {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    [IsCurve k F] [RiemannRochBounds.{u, v} k]
    (hg : genus k F = 0) (D : Divisor k F) (h : deg D = 0) :
    ∃ z, divs z = D := by
  obtain ⟨z, -, hz⟩ := exists_effective (D := -D) (by simp [hg, h])
  exact ⟨z, (eq_of_le_of_deg_eq (sub_nonneg.mp hz) (by simp [h])).symm⟩

variable {F : Type v} [Field F] [Algebra qbar F] [IsCurve qbar F]
  [RiemannRochBounds.{0, v} qbar]

private lemma coordinate (hg : genus qbar F = 0) {A B O : Place qbar F}
    (h : A ≠ B) (ha : O ≠ A) (hb : O ≠ B) :
    ∃ t : F, fdeg (k := qbar) t = 1 ∧ A ∈ marks qbar ![1, t] ∧ B ∈ marks qbar ![1, t] ∧
      poles ((t - 1)⁻¹) ≤ single O 2 := by
  obtain ⟨z, hz⟩ := principal hg (single B 1 - single A 1) (by simp)
  have za : A.ord z = -1 := by
    rw [← divs_apply, hz]
    simp [h]
  have zb : B.ord z = 1 := by
    rw [← divs_apply, hz]
    simp [h.symm]
  have zo : O.ord z = 0 := by
    rw [← divs_apply, hz]
    simp [ha, hb]
  have hres : O.res z ≠ 0 := O.res_ne_zero_iff.mpr
    ⟨A.ne_zero_of_ord_ne (by simp [za]), zo⟩
  have hzp : poles z = single A 1 := by
    refine le_antisymm ((poles_le_iff (by simp)).mpr ?_)
      ((single_le_divisor (poles_nonneg z)).mpr ?_)
    · rw [hz, neg_sub]
      simp
    · simp [poles_apply, za]
  let t := algebraMap qbar F (O.res z)⁻¹ * z
  have ht : poles t = single A 1 := (poles_C_mul (inv_ne_zero hres) z).trans hzp
  have hd : fdeg (k := qbar) t = 1 := by simp [fdeg, ht]
  refine ⟨t, hd, ⟨1, 0, ?_⟩, ⟨1, 0, ?_⟩, ?_⟩
  · change A.ord t ≠ A.ord 1
    simp only [t, A.ord_C_mul (inv_ne_zero hres), za, Place.ord_one]
    decide
  · change B.ord t ≠ B.ord 1
    simp only [t, B.ord_C_mul (inv_ne_zero hres), zb, Place.ord_one]
    decide
  have res : O.res t = 1 := by
    unfold t
    rw [O.res_mul (O.reg_algebraMap _) zo.ge, O.res_algebraMap, inv_mul_cancel₀ hres]
  -- The reciprocal of `t - 1` has no other pole.
  rw [← map_one (algebraMap qbar F)]
  have hnc := fdeg_pos_iff.mp (show 0 < fdeg (k := qbar) t by rw [hd]; decide)
  have v : O.value t = some 1 := O.value_eq_some_iff.mpr
    ⟨O.reg_of_res_ne (by rw [res]; exact one_ne_zero), res⟩
  change fiberDiv t (some 1) ≤ _
  have hp : single O 1 ≤ fiberDiv t (some 1) :=
    (single_le_divisor (fiberDiv_nonneg _ _)).mpr (Int.add_one_le_iff.mpr (hnc.fiberDiv_pos.mpr v))
  rw [← eq_of_le_of_deg_eq hp (by simp [deg_fiberDiv, hd])]
  simp

variable {f : Fin 4 → F} {c : ℝ} (s : Finset (Place qbar F))

private lemma rational_setup (hg : genus qbar F = 0) (hs : marks qbar f ⊆ s)
    (hm : 0 < deg (lineDiv qbar f)) (hle : c * (s.card - 2 : ℝ) ≤ deg (lineDiv qbar f)) :
    Nonempty (Setup f c) := by
  classical
  obtain ⟨A, B, O, S, h, ha, hb, hO, hS, card⟩ := pick_two s
  obtain ⟨t, hd, hA, hB, hp⟩ := coordinate hg h ha hb
  have hnc : Nonconstant qbar t := fdeg_pos_iff.mp (by rw [hd]; decide)
  choose P hP using fun n : ℕ => hnc.exists_value (some (9 ^ (2 ^ n)))
  simp only [Place.value_eq_some_iff] at hP
  exact ⟨{
    O
    t
    t_ne := hnc.ne_zero
    x := (t - 1)⁻¹
    poles_x := hp
    S
    origin := hO
    cover := by
      intro Q hQ
      have hmem := hS (hs hQ)
      simp only [Finset.mem_insert] at hmem
      rcases hmem with rfl | rfl | hmem
      · exact .inl hA
      · exact .inl hB
      · exact .inr hmem
    cost := by
      rw [card]
      rcases le_total 2 s.card with hh | hh
      · simpa only [Nat.cast_sub hh, Nat.cast_ofNat] using hle
      · simpa only [Nat.sub_eq_zero_of_le hh, Nat.cast_zero, mul_zero] using
          (show (0 : ℝ) ≤ deg (lineDiv qbar f) by exact_mod_cast hm.le)
    j := Equiv.refl _
    σ := AlgEquiv.refl
    σt := rfl
    σx := rfl
    ord_j _ _ := rfl
    res_j _ _ := rfl
    pair Q := principal hg _ (by simp)
    P
    a := 9
    power n := by simpa using (hP n).2
    fast := by
      have eq (n) : (P n).res ((t - 1)⁻¹) = (9 ^ (2 ^ n) - 1)⁻¹ := by
        rw [Place.res_inv, (P n).res_sub (hP n).1 (P n).reg_one, Place.res_one, (hP n).2]
      simp_rw [eq]
      exact rational
    fixed := by
      refine ⟨⊥, inferInstance, {t}, (fdeg_eq_one_iff hnc).mp hd, ?_⟩
      rintro n _ rfl
      apply and_self_iff.mpr
      rw [(hP n).2]
      exact pow_mem (ofNat_mem _ 9) _
  }⟩

private lemma elliptic_setup [Classification.{v, v}] (hg : genus qbar F = 1) (hs : marks qbar f ⊆ s)
    (hle : c * s.card ≤ deg (lineDiv qbar f)) : Nonempty (Setup f c) := by
  classical
  obtain ⟨O, hO⟩ : ∃ O, s.Nonempty → O ∈ s := by
    by_cases h : s.Nonempty
    · obtain ⟨O, h⟩ := h
      exact ⟨O, fun _ => h⟩
    · obtain ⟨O⟩ := nonempty_place (k := qbar) F
      exact ⟨O, fun h' => (h h').elim⟩
  obtain ⟨d⟩ := Classification.cubic hg O
  let j := placeEquiv d.σ
  have hj : j O = O := by
    have h : poles d.x (j O) = poles d.x O := by simp [j, poles_apply, d.σx]
    rw [d.poles_x, Finsupp.single_eq_same] at h
    by_contra hn
    simp [hn] at h
  obtain ⟨X, Y, heq, fast, E, _, hXY⟩ := elliptic d.a d.b
  choose P _ px py using fun n => d.lift (X n) (Y n) (heq n)
  exact ⟨{
    O
    t := 1
    t_ne := one_ne_zero
    x := d.x
    poles_x := d.poles_x.le
    S := s
    origin := hO
    cover := hs.trans Set.subset_union_right
    cost := hle
    j
    σ := d.σ
    σt := map_one _
    σx := d.σx
    ord_j := placeEquiv_ord d.σ
    res_j := placeEquiv_res d.σ
    pair Q := by
      by_cases h : Q = O
      · refine ⟨1, ?_⟩
        rw [h, hj, divs_one, ← Finsupp.single_add]
        norm_num
      · exact ⟨_, d.div_x Q (j Q) h (placeEquiv_ord d.σ Q)⟩
    P
    a := 1
    power _ := by simp
    fast := by simp_rw [px]; exact fast
    fixed := by
      refine ⟨E, inferInstance, _, d.generate, ?_⟩
      rintro n _ (rfl | rfl)
      · simpa only [j, placeEquiv_res, d.σx, px, and_self] using (hXY n).1
      · unfold j
        rw [placeEquiv_res, d.σy, Place.res_neg, py]
        exact ⟨(hXY n).2, E.neg_mem (hXY n).2⟩
  }⟩

private lemma setup [Classification.{v, v}] (hs : marks qbar f ⊆ s)
    (hm : 0 < deg (lineDiv qbar f)) (hg : genus qbar F ≤ 1)
    (hle : c * (2 * genus qbar F - 2 + s.card : ℝ) ≤ deg (lineDiv qbar f)) :
    Nonempty (Setup f c) := by
  rcases show genus qbar F = 0 ∨ genus qbar F = 1 by omega with h | h <;> rw [h] at hle
  · apply rational_setup s h hs hm
    linear_combination hle
  · apply elliptic_setup s h hs
    linear_combination hle

end Necessity

/-- Curves in the genus-zero and genus-one exceptional ranges have unbounded height excess
in a fixed number field. -/
public theorem necessity [FunctionFieldTheory.{0, 0} qbar] [HeightMachine]
    [LowGenus.Classification.{0, 0}] : Necessity := by
  intro F _ _ _ f hf hm c hc hg hle
  have hs := marks_finite (k := qbar) f
  rw [Set.ncard_eq_toFinset_card _ hs] at hle
  obtain ⟨w⟩ := Necessity.setup hs.toFinset (by simp) hm hg hle
  exact w.excess hc hf hm

end AbcDConjecture.Vojta.Unbounded.Four
