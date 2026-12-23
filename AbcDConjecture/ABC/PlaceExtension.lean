/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Value
public import AbcDConjecture.Transcendence.Arith.Gauge.NFLaws
import AbcDConjecture.Transcendence.Arith.Place.Product

/-! # Absolute values and weighted means under extension of number fields -/

public section

namespace AbcDConjecture.ABC

open Real
open AbcDConjecture.Transcendence.Arith Gauge

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

private lemma step_le_abv (v : FinPlace K) {x : K} (h : 1 < v.abv x) : v.step ≤ v.abv x :=
  le_of_not_gt fun h' => h.not_ge ((v.abv_lt_step_iff x).mp h')

lemma step_le_step_comap (g : K →+* L) (w : FinPlace L) :
    w.step ≤ (w.comap g).step := by
  obtain ⟨x, hx⟩ := (w.comap g).exists_abv_eq_step_zpow 1
  rw [zpow_one, FinPlace.abv_comap] at hx
  exact (step_le_abv w (hx.symm ▸ FinPlace.one_lt_step (w.comap g))).trans_eq hx

lemma hasMean_comap (g : K →+* L) {f : Place K → ℝ} {m} (hf : HasMean f m) :
    HasMean (fun w => f (Place.comap g w)) m :=
  ⟨Place.hasFiniteSupport_comap g hf.light,
    (Place.weighted_comap g hf.light).trans hf.eq⟩

end AbcDConjecture.ABC
