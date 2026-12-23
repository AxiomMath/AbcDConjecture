/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
public import Mathlib.Order.Filter.Cofinite
import AbcDConjecture.Transcendence.Arith.Adelic.Basic
import AbcDConjecture.Transcendence.Arith.Adelic.Defs
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.Evaluation
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.TropicalTransfer
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! # Good-prime tropical evaluations for Theorem 2 -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith Filter
open Vojta.Geometry Vojta.Unbounded.Four Vojta.Unbounded.Four.CurveHeight

private lemma tropical_values {F : Type} [Field F] [Algebra qbar F]
    {D : Divisor qbar F} {L : Place qbar F → Emb qbar → ℝ} (hL : Tropical D L) :
    ∃ s : Finset F, ∀ (Q : Place qbar F) (E : IntermediateField ℚ qbar),
      (∀ f ∈ s, Q.res f ∈ E) → ∀ v : Emb qbar,
      ∃ a : qbar, a ∈ E ∧ a ≠ 0 ∧ L Q v = Real.log (v.abv a) := by
  classical
  induction hL with
  | zero => exact ⟨∅, fun _ E _ _ ↦ ⟨1, E.one_mem, one_ne_zero, by simp⟩⟩
  | @of_ne_zero f _ =>
    refine ⟨{f}, fun Q E hf v ↦ ?_⟩
    by_cases hn : Q.res f = 0
    · exact ⟨1, E.one_mem, one_ne_zero, by simp [ld, hn]⟩
    · exact ⟨Q.res f, hf f (Finset.mem_singleton_self _), hn, rfl⟩
  | sub _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun Q E hf v ↦ ?_⟩
    obtain ⟨a, ha, ha0, ea⟩ := hs Q E (fun f h ↦ hf f (Finset.mem_union_left _ h)) v
    obtain ⟨b, hb, hb0, eb⟩ := ht Q E (fun f h ↦ hf f (Finset.mem_union_right _ h)) v
    exact ⟨a / b, E.div_mem ha hb, div_ne_zero ha0 hb0, by
      rw [Pi.sub_apply, Pi.sub_apply, ea, eb, map_div₀,
        Real.log_div (v.abv.pos ha0).ne' (v.abv.pos hb0).ne']⟩
  | @sup _ _ L M _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun Q E hf v ↦ ?_⟩
    rw [Pi.sup_apply, Pi.sup_apply]
    rcases le_total (L Q v) (M Q v) with h | h
    · rw [sup_eq_right.mpr h]
      exact ht Q E (fun f hf' ↦ hf f (Finset.mem_union_right _ hf')) v
    · rw [sup_eq_left.mpr h]
      exact hs Q E (fun f hf' ↦ hf f (Finset.mem_union_left _ hf')) v

private lemma ram_zero_large (E : Type) [Field E] [NumberField E] :
    ∃ B : ℕ, ∀ (w : Transcendence.Arith.Place E) (p : Nat.Primes),
      B < p.val → w.base = some p → ArithmeticJacobian.ram w = 0 := by
  classical
  let s := (ArithmeticJacobian.finiteSupport_ram (K := E)).toFinset
  let f (w : Transcendence.Arith.Place E) : ℕ :=
    match w.base with
    | none => 0
    | some p => p.val
  refine ⟨s.sup f, fun w p hp hw ↦ ?_⟩
  by_contra hn
  have hm : w ∈ s := (Set.Finite.mem_toFinset _).mpr hn
  have hf : f w = p.val := by simp [f, hw]
  exact hp.not_ge (hf ▸ Finset.le_sup (f := f) hm)

private lemma log_multiple {E : Type} [Field E] [NumberField E]
    (w : Transcendence.Arith.Place E) (p : Nat.Primes) (hw : w.base = some p)
    (hr : ArithmeticJacobian.ram w = 0) {a : E} (ha : a ≠ 0) :
    ∃ z : ℤ, Real.log (w.abv a) = (z : ℝ) * Real.log p.val := by
  cases w with
  | inf w => cases hw
  | fin w =>
    have he : w.resPrime = p := Option.some.inj hw
    have hstep := ArithmeticJacobian.ram_add_step w
    rw [hr, zero_add, he] at hstep
    obtain ⟨z, hz⟩ : ∃ z : ℤ, w.abv a = w.step ^ z := ⟨_, w.abv_eq_step ha⟩
    refine ⟨z, ?_⟩
    rw [Transcendence.Arith.Place.abv_fin, hz, Real.log_zpow,
      ← ArithmeticJacobian.step_eq_log, hstep]

private lemma tropical_upper {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
    [FinitenessOfSupport.{0, 0} qbar] {D : Divisor qbar F} {L : Place qbar F → Emb qbar → ℝ}
    (hL : Tropical D L) : ∃ A : ℝ, D ≤ 0 → ∀ Q v, L Q v ≤ A := by
  by_cases hD : D ≤ 0
  · obtain ⟨c, hc, h⟩ := hL.compare Tropical.zero hD
    obtain ⟨A, hA⟩ := hc.bounded
    exact ⟨A, fun _ Q v ↦ (by simpa using h Q v : L Q v ≤ c v).trans
      ((le_abs_self _).trans (hA v))⟩
  · exact ⟨0, fun h ↦ (hD h).elim⟩

/-- In the good-prime calculation for Theorem 2, a tropical expression at rational evaluations
takes integral steps. A nonpositive divisor then gives a local inequality without an additive
constant. -/
public theorem good_tropical {F : Type} [Field F]
    [Algebra qbar F] [IsCurve qbar F] (X : Set F) (hX : IntermediateField.adjoin qbar X = ⊤)
    {D : Divisor qbar F} {L : Place qbar F → Emb qbar → ℝ} (hL : Tropical D L) :
    ∃ B : ℕ, ∀ᶠ Q : Place qbar F in cofinite,
      (∀ f ∈ X, Q.res f ∈ (⊥ : IntermediateField ℚ qbar)) →
      ∀ (p : Nat.Primes) (v : Emb qbar), B < p.val → v.base = some p →
        (∃ z : ℤ, L Q v = (z : ℝ) * Real.log p.val) ∧ (D ≤ 0 → L Q v ≤ 0) := by
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  obtain ⟨s, hs⟩ := tropical_values hL
  obtain ⟨E, hE, hmem⟩ := CurveHeight.res_mem X hX s
  let : NumberField E := hE
  obtain ⟨B₁, hB₁⟩ := ram_zero_large E
  obtain ⟨A, hA⟩ := tropical_upper hL
  obtain ⟨B₂, hB₂⟩ := exists_nat_gt (Real.exp A)
  refine ⟨max B₁ B₂, ?_⟩
  filter_upwards [hmem] with Q hQ hrat p v hp hv
  have hf := hQ E le_rfl (fun f hf ↦ (show (⊥ : IntermediateField ℚ qbar) ≤ E from bot_le)
    (hrat f hf))
  obtain ⟨a, ha, ha0, hval⟩ := hs Q E hf v
  let w := (v.comap E.val.toRingHom).place
  have hw : w.base = some p := by simpa [w] using hv
  have hr := hB₁ w p ((le_max_left _ _).trans_lt hp) hw
  have ha' : (⟨a, ha⟩ : E) ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
  obtain ⟨z, hz⟩ := log_multiple w p hw hr ha'
  have he : L Q v = (z : ℝ) * Real.log p.val := by
    rw [← hz, hval]
    change Real.log (v.abv a) = Real.log ((v.comap E.val.toRingHom).place.abv ⟨a, ha⟩)
    rw [Emb.place_abv, Emb.abv_comap]
    rfl
  refine ⟨⟨z, he⟩, fun hD ↦ ?_⟩
  have hp₁ : (1 : ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  have hlog := Real.log_pos hp₁
  have hlarge : A < Real.log p.val := (Real.lt_log_iff_exp_lt (zero_lt_one.trans hp₁)).mpr
    (hB₂.trans (Nat.cast_lt.mpr ((le_max_right _ _).trans_lt hp)))
  by_contra hpos
  have hzpos : 0 < (z : ℝ) := pos_of_mul_pos_left (he ▸ lt_of_not_ge hpos) hlog.le
  have hz₁ : (1 : ℝ) ≤ z := by
    exact_mod_cast (show (1 : ℤ) ≤ z by exact Int.add_one_le_iff.mpr (Int.cast_pos.mp hzpos))
  have hle : Real.log p.val ≤ L Q v := by
    rw [he]
    exact le_mul_of_one_le_left hlog.le hz₁
  exact hlarge.not_ge (hle.trans (hA hD Q v))

end AbcDConjecture.Extended
