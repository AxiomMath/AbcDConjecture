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
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Vojta.Unbounded.Four.Necessity.LowGenusPoints
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Necessity.Dyadic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
import Mathlib.Data.Finsupp.Indicator
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.HeightProperties
import AbcDConjecture.Vojta.Unbounded.Four.ReducedDivisor

/-!
# Excess is unbounded

Height and radical bounds for dyadically approximating sequences.

* Opposite pairs give cancellation of height errors for at least one of the two signs, without
  canonical heights.
* The radical saving at the places above `2` is detected by `1/(t−1)` or the Weierstrass
  `x`-coordinate. It yields unbounded excess even when the degrees balance.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.Necessity

open AbcDConjecture.Transcendence (qbar)

open AbcDConjecture.Transcendence.Arith (projectiveHeight)
open Filter

variable {F : Type} [Field F] [Algebra qbar F] {f : Fin 4 → F} {c : ℝ}

private lemma radical_pow {E : Type} [Field E] [NumberField E] {ι : Type}
    (x : ι → E) {n : ℕ} (hn : n ≠ 0) :
    radical (fun i => x i ^ n) = radical x := by
  classical
  apply finsum_congr
  intro v
  refine if_congr ?_ rfl rfl
  refine forall₂_congr fun i j => ?_
  rw [map_pow, map_pow]
  exact pow_left_inj₀ zero_le zero_le hn

private lemma rad_coe {E : IntermediateField ℚ qbar} [NumberField E] {ι : Type}
    {x : ι → qbar} (y : ι → E)
    (h : ∀ i, x i = y i) : rad E x = radical y := by
  rw [funext h]
  exact rad_eq fun i => (y i).property

private lemma rad_aux (E : IntermediateField ℚ qbar) [NumberField E] (P : Place qbar F)
    {t : F} {a n : ℕ}
    (h : P.res t = (a : qbar) ^ (2 ^ n)) :
    rad E (fun i => P.res (![1, t] i)) = radical ![1, (a : E)] := by
  rw [← radical_pow _ (show (2 : ℕ) ^ n ≠ 0 by positivity)]
  exact rad_coe _ (fun i => by fin_cases i <;> simp [h])

namespace Setup

variable (w : Setup f c)
open Finsupp (single)

private lemma abs_bound_add {a b c d e : ℝ} (h : |a| ≤ c) (k : |b| ≤ d) (he : e = a + b) :
    |e| ≤ c + d := by
  rw [he]
  exact (abs_add_le ..).trans (add_le_add h k)

variable [IsCurve qbar F] [HeightMachine]

private lemma pair_single (Q : Place qbar F) :
    ∃ C, ∀ P, |divHt P (single Q 1) + divHt (w.j P) (single Q 1) -
      divHt P (single w.O 2)| ≤ C := by
  classical
  obtain ⟨Q, rfl⟩ := w.j.surjective Q
  obtain ⟨z, hz⟩ := w.pair Q
  obtain ⟨A, hA⟩ := divHt_divs z
  rw [hz] at hA
  obtain ⟨B, hB⟩ := divHt_equiv w.σ w.j w.ord_j w.res_j
    (single (w.j Q) 1) (single Q 1) (by simp [Finsupp.single_apply])
  refine ⟨A + B, fun P => ?_⟩
  specialize hA P
  rw [map_sub, map_add] at hA
  exact abs_bound_add hA (hB P) (by abel)

/-- Error cancellation in opposite pairs for any divisor. -/
private lemma pair_sum (D : Divisor qbar F) :
    ∃ C, ∀ P, |divHt P D + divHt (w.j P) D -
      deg D * divHt P (single w.O 2)| ≤ C := by
  induction D using Finsupp.induction with
  | zero => exact ⟨0, by simp⟩
  | single_add Q k D _ _ ih =>
    obtain ⟨A, hA⟩ := w.pair_single Q
    obtain ⟨B, hB⟩ := ih
    refine ⟨|(k : ℝ)| * A + B, fun P => ?_⟩
    have hk := mul_le_mul_of_nonneg_left (hA P) (abs_nonneg (k : ℝ))
    rw [← abs_mul] at hk
    refine abs_bound_add hk (hB P) ?_
    simp only [map_add, deg_single, Int.cast_add]
    rw [show single Q k = k • single Q 1 by simp [Finsupp.smul_single]]
    simp only [map_zsmul, zsmul_eq_mul]
    ring

/-- If L − dR has nonnegative degree, at least one of the pair works. -/
private lemma better (L R : Divisor qbar F) {d : ℝ} (hd : 0 ≤ d) (hle : d * deg R ≤ deg L) :
    ∃ C, ∀ P, ∃ Q, (Q = P ∨ Q = w.j P) ∧ d * divHt Q R ≤ divHt Q L + C := by
  obtain ⟨A, hA⟩ := w.pair_sum L
  obtain ⟨B, hB⟩ := w.pair_sum R
  refine ⟨(A + d * B) / 2, fun P => ?_⟩
  by_cases h : d * divHt P R ≤ divHt P L + (A + d * B) / 2
  · exact ⟨_, .inl rfl, h⟩
  refine ⟨_, .inr rfl, ?_⟩
  have hdeg := mul_le_mul_of_nonneg_right hle
    (divHt_nonneg P (show (0 : Divisor qbar F) ≤ single w.O 2 by simp))
  linear_combination (abs_le.mp (hA P)).1 + d * (abs_le.mp (hB P)).2 + hdeg + (not_le.mp h)

/-- Pick the better sign at each n. Fast growth also ensures genericity. -/
private lemma signed (L R : Divisor qbar F) {d : ℝ} (hd : 0 ≤ d)
    (hle : d * deg R ≤ deg L) (s : Finset F) :
    ∃ (Q : ℕ → Place qbar F) (C : ℝ) (E : IntermediateField ℚ qbar) (_ : NumberField E),
      Tendsto Q atTop cofinite ∧
      (∀ n, d * divHt (Q n) R ≤ divHt (Q n) L + C) ∧
      Fast (fun n => (Q n).res w.x) ∧
      (∀ n, (Q n).res w.t = (w.a : qbar) ^ (2 ^ n)) ∧
      ∀ᶠ n in atTop, ∀ z ∈ s, (Q n).res z ∈ E := by
  obtain ⟨C, hC⟩ := w.better L R hd hle
  choose Q hsign hbound using fun n => hC (w.P n)
  have hres (z : F) (hz : w.σ z = z) (n) : (Q n).res z = (w.P n).res z := by
    rcases hsign n with h | h
    · rw [h]
    · rw [h, w.res_j, hz]
  have hx : Fast (fun n => (Q n).res w.x) := (funext (hres _ w.σx)).symm ▸ w.fast
  have ht : Tendsto Q atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact Function.Injective.tendsto_cofinite fun m n h => hx.injective (by rw [h])
  obtain ⟨E, _, T, hT, hfixed⟩ := w.fixed
  obtain ⟨E₀, _, hmem⟩ := HeightMachine.res_mem T hT s
  refine ⟨Q, C, E ⊔ E₀, NumberField.mk, ht, hbound, hx,
    fun n => (hres _ w.σt n).trans (w.power n), ?_⟩
  filter_upwards [ht.eventually hmem] with n hn
  refine hn _ le_sup_right fun z hz => (show E ≤ E ⊔ E₀ from le_sup_left) ?_
  rcases hsign n with h | h
  · rw [h]; exact (hfixed n z hz).1
  · rw [h]; exact (hfixed n z hz).2

omit [IsCurve qbar F] [HeightMachine] in
open Classical in
/-- The coefficient of the radical splits as `c−1 + 1`: the `c−1` term is measured on `S`, and the
coefficient-one term is measured on `S ∪ {O}`, where the saving occurs. -/
private lemma budget (hm : 0 < deg (lineDiv qbar f)) :
    (c - 1) * deg (Finsupp.indicator w.S (fun _ _ ↦ (1 : ℤ))) ≤
      deg (lineDiv qbar f - Finsupp.indicator (insert w.O w.S) (fun _ _ ↦ (1 : ℤ))) := by
  rw [map_sub, deg_indicator_one, deg_indicator_one, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast]
  rcases w.S.eq_empty_or_nonempty with h | h
  · have h' : (1 : ℝ) ≤ deg (lineDiv qbar f) := by exact_mod_cast hm
    simpa [h] using sub_nonneg.mpr h'
  · rw [Finset.insert_eq_of_mem (w.origin h)]
    linear_combination w.cost

omit [HeightMachine] in
private lemma combine {r y h a b m z A B C D U : ℝ} (hc : 1 < c)
    (ordinary : r ≤ y + a + A) (saving : r ≤ y + b - z + B)
    (better : (c - 1) * a ≤ m - b + C)
    (line : |m - h| ≤ D)
    (large : c * y + (c - 1) * A + B + C + D + U < z) : c * r + U < h := by
  have : 0 < c - 1 := sub_pos.mpr hc
  linear_combination (c - 1) * ordinary + saving + better + (abs_le.mp line).2 + large

include w in
/-- The chosen fixed-field evaluations have unbounded excess over the radical bound. -/
public theorem excess (hc : 1 < c) (hf : ∀ i, f i ≠ 0) (hm : 0 < deg (lineDiv qbar f)) :
    ∃ (E : IntermediateField ℚ qbar) (_ : NumberField E), ∀ U : ℝ,
      ∃ᶠ P : Place qbar F in cofinite, (∀ i, P.res (f i) ∈ E) ∧
        c * rad E (P.res ∘ f) + U < projectiveHeight (P.res ∘ f) := by
  classical
  have hy (i) : ![1, w.t] i ≠ 0 := by fin_cases i <;> simp [w.t_ne]
  obtain ⟨s₀, A, ordinary⟩ :=
    rad_compare f _ hf hy _ (indicator_one_nonneg w.S) (by simpa using w.cover)
  let S₁ := insert w.O w.S
  have hp : poles w.x ≤ 2 • Finsupp.indicator S₁ (fun _ _ ↦ (1 : ℤ)) := by
    refine w.poles_x.trans ((single_le_divisor (nsmul_nonneg (indicator_one_nonneg _) _)).mpr ?_)
    simp [Finsupp.indicator_apply, S₁]
  have cover₁ : marks qbar f ⊆ marks qbar ![1, w.t] ∪ S₁ :=
    w.cover.trans (Set.union_subset_union_right _ (Finset.subset_insert w.O w.S))
  obtain ⟨s₁, B, saving⟩ :=
    rad_compare_save f _ hf hy _ (indicator_one_nonneg S₁) (by simpa using cover₁)
      p2 w.x 2 (by decide) hp
  obtain ⟨Q, C, E, _, hQ, better, fast, power, fixed⟩ :=
    w.signed _ _ (sub_nonneg.mpr hc.le) (w.budget hm)
      (Finset.univ.image f ∪ (s₀ ∪ s₁))
  obtain ⟨D, line⟩ := divHt_lineDiv f hf
  refine ⟨E, inferInstance, fun U => hQ.frequently (Eventually.frequently ?_)⟩
  have t : Tendsto (fun n : ℕ => n * Real.log 2 / ((2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))).atTop_div_const
      (by norm_num)
  have large := t.eventually (eventually_gt_atTop
    (c * radical ![1, (w.a : E)] + (c - 1) * A + B + C + D + U))
  filter_upwards [fixed, hQ.eventually ordinary, hQ.eventually saving, large]
    with n hn ord save big
  refine ⟨fun i => hn _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem f (Finset.mem_univ i))), ?_⟩
  specialize better n
  rw [map_sub] at better
  apply combine hc
    (ord E (fun z hz => hn z (Finset.mem_union_right _ (Finset.mem_union_left _ hz))))
    (save E (fun z hz => hn z (Finset.mem_union_right _ (Finset.mem_union_right _ hz)))
      _ (fun _ hv => fast.proximity hv n))
    better (line _)
  rw [rad_aux E _ (power n)]
  exact big

end Setup

end AbcDConjecture.Vojta.Unbounded.Four.Necessity
