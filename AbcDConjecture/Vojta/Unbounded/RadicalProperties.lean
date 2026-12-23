/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import AbcDConjecture.Vojta.Unbounded.LocalRadical
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Algebra.FiniteSupport.Defs
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Height.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Finite

/-!
# Comparing the projective height and radical in the higher abc inequality
-/

public section

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
open Filter Function

variable {ι E : Type*} [Field E] [NumberField E]

/-- The normalized projective height agrees with the absolute height computed in the field
of definition. -/
lemma tupleHeight_eq [Finite ι] (a : ι → E) : tupleHeight a = projectiveHeight a :=
  (projectiveHeight_eq (Set.finite_range a)).symm

/-- Computing the normalized height after embedding the coordinates gives the same result. -/
lemma tupleHeight_map {L : Type*} [Field L] [NumberField L] [Finite ι]
    (j : E →+* L) (a : ι → E) : tupleHeight (fun i => j (a i)) = tupleHeight a := by
  rw [tupleHeight_eq, tupleHeight_eq, projectiveHeight_map]

/-- Invariance of the normalized height under changing the representative. -/
lemma tupleHeight_smul [Finite ι] (a : ι → E) {t : E} (ht : t ≠ 0) :
    tupleHeight (t • a) = tupleHeight a := by
  simp only [tupleHeight, Height.logHeight_smul_eq_logHeight _ ht]

/-- Each place with unequal coordinate valuations contributes a nonnegative logarithm. -/
lemma radical_nonneg (a : ι → E) : 0 ≤ radical a := by
  apply finsum_nonneg
  intro v
  split
  · exact le_rfl
  · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

section LocalRadical

variable {F : Type} [Field F] [NumberField F]

/-- Infinite places do not contribute to the radical. -/
lemma localRad_inf (a : ι → F) (v : NumberField.InfinitePlace F) :
    localRad a (.inf v) = 0 := by
  unfold localRad
  split <;> rfl

/-- A place contributes nothing when all coordinate absolute values agree. -/
lemma localRad_eq_zero {a : ι → F} {v : Place F} (h : ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = 0 := ite_eq_left h

/-- A place with unequal coordinate absolute values contributes one step. -/
lemma localRad_eq_step {a : ι → F} {v : Place F} (h : ¬ ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = step v := ite_eq_right h

/-- A finite tuple of nonzero coordinates has only finitely many places with nonzero local
radical. -/
lemma localRad_fin [Finite ι] {a : ι → F} (ha : ∀ i, a i ≠ 0) :
    HasFiniteSupport (localRad a) := by
  have h : ∀ᶠ v : Place F in cofinite, ∀ i, v.abv (a i) = 1 :=
    eventually_all.mpr fun i => Place.eventually_one (ha i)
  exact eventually_cofinite.mp <| h.mono fun _ hv =>
    localRad_eq_zero fun i j => (hv i).trans (hv j).symm

/-- The projective radical is the weighted sum of the local radical contributions. -/
lemma radical_eq_mean (a : ι → F) : radical a = Gauge.mean (localRad a) := by
  let f (v : Place F) := v.weight * localRad a v
  change _ = ∑ᶠ v, f v
  symm
  calc
    ∑ᶠ v, f v = ∑ᶠ v ∈ Set.range Place.fin, f v := by
      rw [finsum_mem_def]
      refine finsum_congr fun v => ?_
      cases v with
      | fin w => rw [Set.indicator_of_mem (Set.mem_range_self w)]
      | inf w => simp [Set.indicator, f, localRad_inf]
    _ = ∑ᶠ w, f (.fin w) := finsum_mem_range (fun _ _ h => Place.fin.inj h)
    _ = radical a := by
      unfold radical
      refine finsum_congr fun w => ?_
      dsimp only [f]
      have habv (i j : ι) :
          (Place.fin w).abv (a i) = (Place.fin w).abv (a j) ↔
            w.valuation F (a i) = w.valuation F (a j) := by
        rw [Place.abv_fin, w.abv_eq_val, w.abv_eq_val, w.valToReal_strictMono.injective.eq_iff]
      split
      · rename_i h
        rw [localRad_eq_zero (fun i j => (habv i j).mpr (h i j)), mul_zero]
      · rename_i h
        rw [localRad_eq_step (fun hh => h fun i j => (habv i j).mp (hh i j))]
        exact weight_mul_step w

/-- A common nonzero scalar does not change the local radical. -/
lemma localRad_smul (a : ι → F) {t : F} (ht : t ≠ 0) (v : Place F) :
    localRad (t • a) v = localRad a v := by
  classical
  unfold localRad
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    mul_right_inj' (v.abv.pos ht).ne']

/-- A common nonzero scalar does not change the projective radical. -/
lemma radical_smul (a : ι → F) {t : F} (ht : t ≠ 0) :
    radical (t • a) = radical a := by
  rw [radical_eq_mean, radical_eq_mean, funext (localRad_smul a ht)]

end LocalRadical

end AbcDConjecture.Vojta.Unbounded
