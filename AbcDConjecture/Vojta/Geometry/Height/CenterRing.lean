/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.AdelicBound
public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import AbcDConjecture.Transcendence.Arith.Place.Value
import Mathlib.Data.Finsupp.Order

/-!
# The valuation ring of adelically bounded elements

In an ultraproduct of number fields with one chosen place per factor, bound absolute values
by the exponentials of a single finitely supported bound on rational places. This permits an
arbitrary fixed bound at each chosen rational place, but requires a bound of one away from
those finitely many places. The bounded elements form a valuation ring; its units are exactly
the elements satisfying the corresponding lower bound as well.
-/

public noncomputable section

open Filter AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} (u : Ultrafilter ι) {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
variable (v : ∀ i, Place (F i))

/-- Bounds at finitely many places can be majorized by a bound on rational places. -/
theorem exists_placeBound {f : Place K → ℝ} (hf : Function.HasFiniteSupport f) :
    ∃ C : PlaceBound, ∀ w, f w ≤ C w.base := by
  let g : Place K → PlaceBound := fun w => Finsupp.single w.base (f w)
  obtain ⟨C, hC⟩ := ((show (Function.support f).Finite from hf).image g).bddAbove
  refine ⟨C ⊔ 0, fun w => ?_⟩
  change f w ≤ max (C _) 0
  by_cases hw : f w = 0
  · rw [hw]
    exact le_max_right ..
  refine le_max_of_le_left ?_
  simpa [g] using hC (show g w ∈ _ from ⟨w, hw, rfl⟩) w.base

/-- All place values of a number-field element satisfy a single adelic upper bound. -/
theorem exists_abv_placeBound (a : K) :
    ∃ C : PlaceBound, ∀ w : Place K, w.abv a ≤ Real.exp (C w.base) := by
  obtain ⟨C, hC⟩ := exists_placeBound (Place.hasFiniteSupport_log a)
  exact ⟨C, fun w => (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (hC w))⟩

private def upperSet : Set (Ultrafield u F) :=
  {a | ∃ b, Ultrafield.mk b = a ∧
    ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv (b i) ≤ Real.exp (C (v i).base)}

private theorem triangle (w : Place K) {a b : K} {M : ℝ}
    (ha : w.abv a ≤ Real.exp M) (hb : w.abv b ≤ Real.exp M) :
    w.abv (a + b) ≤ Real.exp (Finsupp.single none (Real.log 2) w.base + M) := by
  by_cases hw : w.IsInf
  · rw [show w.base = none from hw, Finsupp.single_eq_same, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), two_mul]
    exact (w.abv.add_le ..).trans (add_le_add ha hb)
  · rw [Finsupp.single_eq_of_ne (show w.base ≠ none from hw), zero_add]
    exact (w.isNonarchimedean hw ..).trans (max_le ha hb)

/-- The valuation ring of adelically bounded elements at the chosen ultrasequence of places. -/
def centerRing : ValuationSubring (Ultrafield u F) where
  carrier := upperSet u v
  zero_mem' := ⟨0, map_zero _, 0, Eventually.of_forall fun _ => by simp⟩
  one_mem' := ⟨1, map_one _, 0, Eventually.of_forall fun _ => by simp⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, C, h⟩
    exact ⟨-a, map_neg .., C, by simpa using h⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, C, ha⟩ ⟨b, rfl, D, hb⟩
    refine ⟨a + b, map_add .., Finsupp.single none (Real.log 2) + (C ⊔ D), ?_⟩
    filter_upwards [ha, hb] with i ha hb
    exact triangle (v i) (ha.trans (Real.exp_le_exp.mpr (le_max_left ..)))
      (hb.trans (Real.exp_le_exp.mpr (le_max_right ..)))
  mul_mem' := by
    rintro _ _ ⟨a, rfl, C, ha⟩ ⟨b, rfl, D, hb⟩
    refine ⟨a * b, map_mul .., C + D, ?_⟩
    filter_upwards [ha, hb] with i ha hb
    rw [Finsupp.add_apply, Real.exp_add, Pi.mul_apply, map_mul]
    exact mul_le_mul ha hb ((v i).abv.nonneg _) (Real.exp_pos _).le
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ := Ultrafield.mk_surjective x
    have : ∀ᶠ i in u, (v i).abv (a i) ≤ 1 ∨ 1 ≤ (v i).abv (a i) :=
      Eventually.of_forall fun _ => le_total ..
    rcases Ultrafilter.eventually_or.mp this with h | h
    · exact Or.inl ⟨a, rfl, 0, by simpa using h⟩
    · refine Or.inr ⟨a⁻¹, Ultrafield.mk_inv a, 0, ?_⟩
      filter_upwards [h] with i hi
      simpa using inv_le_one_of_one_le₀ hi

/-- Membership can be read using any representative of the element of the ultraproduct. -/
theorem mk_mem_centerRing (a : ∀ i, F i) :
    Ultrafield.mk a ∈ centerRing u v ↔
      ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv (a i) ≤ Real.exp (C (v i).base) := by
  refine ⟨?_, fun h => ⟨a, rfl, h⟩⟩
  rintro ⟨b, e, C, hb⟩
  refine ⟨C, ?_⟩
  filter_upwards [Ultrafield.mk_eq_mk.mp e, hb] with i hi hi'
  rwa [← hi]

variable {u v}

/-- The units of the center ring admit an adelic lower bound away from zero. -/
theorem isUnit_centerRing {a : ∀ i, F i} {b : centerRing u v} (e : b.val = Ultrafield.mk a) :
    IsUnit b ↔ ∃ C : PlaceBound, ∀ᶠ i in u, Real.exp (-(C (v i).base)) ≤ (v i).abv (a i) := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨d, hd⟩
    rcases d.property with ⟨c, ec, C, hc⟩
    have : Ultrafield.mk (u := u) (a * c) = Ultrafield.mk 1 := by
      rw [map_one, map_mul, ← e, ec]
      exact congrArg Subtype.val hd
    refine ⟨C, ?_⟩
    filter_upwards [hc, Ultrafield.mk_eq_mk.mp this] with i hi he
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      (1 : ℝ) = (v i).abv (a i) * (v i).abv (c i) := by
        rw [← map_mul, show a i * c i = 1 from he, map_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi ((v i).abv.nonneg _)
  · rintro ⟨C, h⟩
    have hb : b.val ≠ 0 := by
      rw [e, Ultrafield.mk_ne_zero]
      exact h.mono fun i hi => (v i).abv.pos_iff.mp ((Real.exp_pos _).trans_le hi)
    refine ⟨⟨b.val⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hb)⟩
    rw [e, ← Ultrafield.mk_inv, mk_mem_centerRing]
    refine ⟨C, ?_⟩
    filter_upwards [h] with i hi
    rw [Pi.inv_apply, map_inv₀, inv_le_comm₀ ((Real.exp_pos _).trans_le hi) (Real.exp_pos _),
      ← Real.exp_neg]
    exact hi

end AbcDConjecture.Vojta.Geometry
