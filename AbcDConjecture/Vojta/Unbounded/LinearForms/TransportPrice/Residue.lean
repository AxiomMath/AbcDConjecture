/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Tail
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import AbcDConjecture.Transcendence.Tensor.Price
public import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Decodability
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic

/-! # Picking a residue for activation

The packet and ambient dimensions grow polynomially in the prime. For a fixed
integral focus tensor and width budget, choose a residue that decodes, recovers
the price on the focus tensored with a packet wire, and admits the midpoint rule
on the stacked error tensor. No intermediate restriction dimensions are needed.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Data

open AbcDConjecture.ABC AbcDConjecture.ABC.Cost
open AbcDConjecture.ExtendedRiemannHypothesis AbcDConjecture.Transcendence.Tensor NumberField Filter

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

/-- Select a prime and residue whose recovery budget bounds both the wire and the tail. -/
theorem select_residue (hd : d.Decodable)
    {H : ColdPrice K} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 K) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H r.red L F ∧
      Nat.card X * Nat.card (Fin σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := σ.N * (Nat.card d.D ^ σ.n) ^ 2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  obtain ⟨R, hR⟩ := recov r.red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p, hp, r, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ σ.n * Nat.card r.V ^ σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e) ^ σ.n * (p ^ e) ^ σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

end AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Data
