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
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import AbcDConjecture.Vojta.Unbounded.LocalRadical
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import AbcDConjecture.Vojta.Unbounded.RamificationMean
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.ABC.PlaceExtension
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Unbounded.RadicalProperties

/-!
# The projective radical in field extensions

The radical cannot increase under extension of the ambient field. In a tower over a fixed
base, adding the charge for relative ramification reverses the comparison.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Transcendence.Arith.Gauge

variable {ι : Type*} {M E : Type} [Field M] [NumberField M] [Field E] [NumberField E]

/-- The radical of a finite nonzero-coordinate tuple is the mean of its local contributions. -/
lemma hasMean_localRad [Finite ι] {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    HasMean (localRad a) (radical a) :=
  ⟨localRad_fin ha, (radical_eq_mean a).symm⟩

/-- The local radical upstairs is bounded by its value at the restricted place. -/
lemma localRad_map_le (j : M →+* E) (a : ι → M) (w : Place E) :
    localRad (fun i => j (a i)) w ≤ localRad a (w.comap j) := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_rfl
  · exact step_comap_ge M j w

/-- Embedding the coordinates in a larger number field cannot increase the radical. -/
lemma radical_map_le [Finite ι] (j : M →+* E) {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical (fun i => j (a i)) ≤ radical a :=
  (hasMean_localRad (fun i => (map_ne_zero j).mpr (ha i))).le
    (ABC.hasMean_comap j (hasMean_localRad ha)) (localRad_map_le j a)

variable [Algebra M E]

/-- The local relative ramification charge covers the drop in radical contribution. -/
lemma localRad_comap_le (a : ι → M) (w : Place E) :
    localRad a (w.comap (algebraMap M E)) ≤
      localRad (fun i => algebraMap M E (a i)) w + localCharge M w := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_add_of_nonneg_right (localCharge_nonneg M w)
  · rw [localCharge, add_sub_cancel]

/-- The radical plus the ramification charge from a fixed base is nondecreasing under
extension along a tower of number fields. -/
lemma radical_add_charge_le [Finite ι] (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical a + charge F M ≤ radical (fun i => algebraMap M E (a i)) + charge F E :=
  add_charge_le F M E (hasMean_localRad ha)
    (hasMean_localRad (fun i => (map_ne_zero _).mpr (ha i))) (localRad_comap_le a)

end AbcDConjecture.Vojta.Unbounded
