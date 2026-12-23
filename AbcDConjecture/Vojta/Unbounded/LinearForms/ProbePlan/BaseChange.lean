/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Gauge.Defs
public import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Unbounded.LinearForms.ProbePlan.Format
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.Value

/-!
# Base change of probe savings
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.ProbePlan

open Real NumberField
open AbcDConjecture.Transcendence.Arith Gauge

variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [DecidableEq β]
    {K : Type} [Field K] [NumberField K]

/-- Probe savings for one tuple. -/
structure HasSavings (T J : ℕ) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  upper : ∀ b (v : Place K) i m,
    v.abv (F.S T J z b i m).val ≤ exp (arch v (3 * (T * H)))
  saving : ∃ f : Place K → ℝ, Light f ∧ mean f ≤ -(1 / (E : ℝ)) * (T * H) ∧
    ∀ v, ∃ b, ∀ i m, v.abv (F.S T J z b i m).val ≤ exp (f v)

variable {F} {T J : ℕ} {H : ℝ} {z : σ → 𝓞 K} {L : Type} [Field L] [NumberField L]

lemma HasSavings.map (h : F.HasSavings T J H z) (g : K →+* L) :
    F.HasSavings T J H (RingOfIntegers.mapRingHom g ∘ z) := by
  have he (b) (v : Place L) (i m) :
      v.abv (F.S T J (RingOfIntegers.mapRingHom g ∘ z) b i m).val =
        (v.comap g).abv (F.S T J z b i m).val := by
    rw [← S_map, Place.abv_comap]
    rfl
  constructor
  · intro b v i m
    rw [he]
    have ha (x : ℝ) : arch (v.comap g) x = arch v x := by
      classical
      unfold arch
      exact if_congr (Place.isInf_comap g v) rfl rfl
    rw [← ha]
    exact h.upper b (v.comap g) i m
  · obtain ⟨f, fl, fm, fs⟩ := h.saving
    refine ⟨fun v => f (v.comap g), Place.hasFiniteSupport_comap g fl,
      (Place.weighted_comap g fl).trans_le fm, fun v => ?_⟩
    simpa only [he] using fs (v.comap g)

end AbcDConjecture.Vojta.Unbounded.LinearForms.ProbePlan
