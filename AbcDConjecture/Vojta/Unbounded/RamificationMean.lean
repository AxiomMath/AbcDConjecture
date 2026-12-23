/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Gauge.Basic
public import AbcDConjecture.Transcendence.Arith.Gauge.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Transcendence.Arith.Place.Relative
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
import AbcDConjecture.ABC.PlaceExtension
import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.RelativeLemmas
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs

/-!
# Relative ramification as a weighted mean

The relative charge is the weighted mean of the drop in logarithmic step size in a field
extension. This description gives additivity in towers and a comparison for local counts.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence.Arith NumberField
open AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

section

variable (F : Type) [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E]

/-- At a finite place, restriction multiplies the logarithmic step by the relative
ramification index. -/
lemma step_comap_fin (i : F →+* E) (w : FinPlace E) :
    step (w.place.comap i) = (w.relE i : ℝ) * step w.place := by
  rw [Place.comap_fin, step_eq_log, step_eq_log, ← Real.log_pow, FinPlace.step_pow_relE rfl]

/-- Restricting a place cannot decrease its logarithmic step. -/
lemma step_comap_ge (i : F →+* E) (w : Place E) : step w ≤ step (w.comap i) := by
  cases w with
  | inf _ => exact le_rfl
  | fin w =>
    rw [Place.comap_fin, step_eq_log, step_eq_log]
    exact Real.log_le_log w.step_pos (ABC.step_le_step_comap i w)

variable [Algebra F E]

omit [NumberField F] [NumberField E] in
/-- The relative ramification index agrees with the ideal-theoretic index. -/
lemma relE_eq_ramificationIdx (w : FinPlace E) :
    w.relE (algebraMap F E) = w.asIdeal.ramificationIdx (𝓞 F) := rfl

/-- Local relative ramification charge at the normalization for `Gauge.mean`. -/
def localCharge (w : Place E) : ℝ := step (w.comap (algebraMap F E)) - step w

/-- At a finite place the local charge is its logarithmic step multiplied by
`e - 1`, where `e` is the relative ramification index. -/
lemma localCharge_fin (w : FinPlace E) :
    localCharge F w.place = ((w.relE (algebraMap F E) : ℝ) - 1) * step w.place := by
  rw [localCharge, step_comap_fin, sub_mul, one_mul]

/-- The local relative ramification charge is nonnegative. -/
lemma localCharge_nonneg (w : Place E) : 0 ≤ localCharge F w :=
  sub_nonneg.mpr (step_comap_ge F _ w)

/-- Infinite places contribute no local relative ramification charge. -/
lemma localCharge_inf (v : InfinitePlace E) :
    localCharge F (Place.inf v) = 0 := sub_self 0

variable (E)

/-- Only finitely many places contribute to the relative ramification charge. -/
lemma finiteSupport_localCharge : Function.HasFiniteSupport (localCharge F (E := E)) := by
  apply Filter.eventually_cofinite.mp
  rw [Place.eventually_iff_fin]
  filter_upwards [FinPlace.eventually_relE (algebraMap F E)] with w hw
  rw [localCharge_fin, hw, Nat.cast_one, sub_self, zero_mul]

/-- The global relative ramification cost equals the weighted mean of the local charges. -/
lemma charge_eq_mean : charge F E = Gauge.mean (localCharge F (E := E)) := by
  have h : Function.HasFiniteSupport fun v : Place E => v.weight * localCharge F v :=
    (finiteSupport_localCharge F E).mul_right _
  rw [Gauge.mean_place, Place.finsum_split h, Finset.sum_eq_zero (by simp [localCharge_inf]),
    zero_add, charge, div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun w => ?_
  rw [localCharge_fin, mul_left_comm (Place.weight _), weight_mul_step,
    relE_eq_ramificationIdx, div_eq_mul_inv, ← mul_assoc]

/-- The local relative charges have mean equal to the normalized relative ramification cost. -/
lemma hasMean_localCharge : Gauge.HasMean (localCharge F (E := E)) (charge F E) :=
  ⟨finiteSupport_localCharge F E, (charge_eq_mean F E).symm⟩

/-- The relative ramification cost is nonnegative. -/
lemma charge_nonneg : 0 ≤ charge F E := by
  rw [charge_eq_mean]
  exact Gauge.mean_nonneg (finiteSupport_localCharge F E) (localCharge_nonneg F)

/-- The trivial extension has zero relative ramification cost. -/
lemma charge_self : charge F F = 0 := by
  have h : localCharge F = fun _ : Place F => 0 := by
    funext v
    rw [localCharge, Algebra.algebraMap_self, Place.comap_id, sub_self]
  rw [charge_eq_mean, h, Gauge.mean_zero]

end

section

variable (F : Type) [Field F] [NumberField F]
variable (M : Type) [Field M] [NumberField M]
variable (E : Type) [Field E] [NumberField E]
variable [Algebra F M] [Algebra F E] [Algebra M E]
variable [IsScalarTower F M E]

/-- Local relative charges add in towers, evaluating the lower charge at the
restricted place. -/
lemma localCharge_tower (w : Place E) :
    localCharge F w = localCharge F (w.comap (algebraMap M E)) + localCharge M w := by
  rw [localCharge, localCharge, localCharge, IsScalarTower.algebraMap_eq F M E,
    Place.comap_comp, sub_add_sub_cancel]

/-- The normalized relative ramification cost is additive in towers. -/
lemma charge_tower : charge F E = charge F M + charge M E := by
  rw [charge_eq_mean,
    ← ((ABC.hasMean_comap (algebraMap M E) (hasMean_localCharge F M)).add
      (hasMean_localCharge M E)).eq]
  exact congrArg Gauge.mean (funext (localCharge_tower F M E))

/-- If local counts upstairs lose at most the drop in logarithmic step under base extension,
then their mean plus relative charge cannot decrease. -/
lemma add_charge_le {f : Place M → ℝ} {g : Place E → ℝ} {x y : ℝ}
    (hf : Gauge.HasMean f x) (hg : Gauge.HasMean g y)
    (h : ∀ w, f (w.comap (algebraMap M E)) ≤ g w + localCharge M w) :
    x + charge F M ≤ y + charge F E := by
  rw [charge_tower F M E, add_comm (charge F M), ← add_assoc]
  exact add_le_add_left
    ((ABC.hasMean_comap (algebraMap M E) hf).le (hg.add (hasMean_localCharge M E)) h) _

end

end AbcDConjecture.Vojta.Unbounded
