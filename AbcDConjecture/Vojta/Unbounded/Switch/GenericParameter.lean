/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

import AbcDConjecture.Transcendence.Arith.Gauge.NF
public import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Product
public import AbcDConjecture.Vojta.Unbounded.Switch.AsymptoticBounds
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
import AbcDConjecture.Vojta.Unbounded.Switch.Evaluation
public import AbcDConjecture.Vojta.Unbounded.Switch.LocalParameters
public import AbcDConjecture.Vojta.Unbounded.Switch.SpecializationPrecision
public import AbcDConjecture.Vojta.Unbounded.Transfer.NegligibleFieldCost
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Countable
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.Cocardinal
import Mathlib.Tactic.LinearCombination

/-! # Availability of generic parameters

The tolerance permits a growing number of parameters at each index. There is a parameter in the
stage field outside any prescribed countable set.
-/

namespace AbcDConjecture.Vojta.Unbounded.Switch.Stage

open AbcDConjecture.Transcendence.Arith Real Filter

variable {s : Stage} {I : Type} {x : I → s.K}
variable {S : ∀ i, Finset (Place (s.F i))} {q : ∀ i, Place (s.F i) → ℝ}

private lemma exists_generic (P : ∀ i, s.F i → Prop) (D : ℝ) {N : s.ι → ℕ}
    (hN : Tendsto N s.u atTop)
    (hmany : ∀ᶠ i in s.u, ∃ T : Finset (s.F i), N i < T.card ∧
      ∀ z ∈ T, P i z ∧ NumberField.absLogHeight₁ z ≤ D * s.H i)
    {G : s.K → Prop} (hG : ∀ᶠ t in cocountable, G t) :
    ∃ t, G t ∧ ∀ᶠ i in s.u, P i (s.ev t i) := by
  classical
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp (mem_cocountable.mp hG)
  let L i := (Finset.range (N i)).image (fun n => s.ev (f n) i)
  let Q i z := P i z ∧ NumberField.absLogHeight₁ z ≤ D * s.H i ∧ z ∉ L i
  have hQ : ∀ᶠ i in s.u, Q i (Classical.epsilon (Q i)) := by
    filter_upwards [hmany] with i hi
    obtain ⟨T, hcard, hT⟩ := hi
    have hL : (L i).card ≤ N i := Finset.card_image_le.trans_eq (Finset.card_range _)
    obtain ⟨z, hz, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card (hL.trans_lt hcard)
    exact Classical.epsilon_spec ⟨z, (hT z hz).1, (hT z hz).2, hne⟩
  obtain ⟨t, ht⟩ := s.exists_ev (fun i => Classical.epsilon (Q i))
    ⟨D, hQ.mono fun _ h => h.2.1⟩
  replace hQ : ∀ᶠ i in s.u, Q i (s.ev t i) :=
    (ht.and hQ).mono fun _ h => h.1.symm ▸ h.2
  refine ⟨t, ?_, hQ.mono fun _ h => h.1⟩
  by_contra htg
  obtain ⟨n, rfl⟩ := hf (show t ∈ {z | G z}ᶜ from htg)
  obtain ⟨i, hn, hi⟩ := ((hN.eventually_gt_atTop n).and hQ).exists
  exact hi.2.2 (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)

/-- Choose a parameter satisfying the local constraints eventually and avoiding a countable set. -/
public theorem generic_parameter (hc : NegligibleFieldCost s.u s.H s.F)
    (hS : Admissible x S)
    {w : ∀ i, Place (s.F i)} (hw : ∀ i, (w i).IsInf)
    (τ : ∀ i, Place (s.F i) → Bool) (hq : Precision S q) {ε : ℝ} (hε : 0 < ε)
    {G : s.K → Prop} (hG : ∀ᶠ t in cocountable, G t) :
    ∃ t, G t ∧ ∀ᶠ i in s.u,
      Parameter (S i) (w i) (τ i) (q i) (ε * s.H i) (s.ev t i) := by
  let B i := ε / 2 * s.H i
  have hB : Tendsto B s.u atTop := s.tends.const_mul_atTop (half_pos hε)
  obtain ⟨C, hC⟩ := hq.small
  obtain ⟨D, hD⟩ := hS.small
  let base : Option Nat.Primes := some ⟨2, Nat.prime_two⟩
  refine exists_generic (fun i => Parameter (S i) (w i) (τ i) (q i) (ε * s.H i))
    (ε + C + D) (tendsto_nat_floor_atTop.comp hB) ?_ hG
  filter_upwards [hC, hD, hS.exhaust none, hS.exhaust base,
    hB.eventually_ge_atTop 0, hc.fieldLoss (half_pos hε)] with i hCi hDi hinf hbase hBi hloss
  obtain ⟨v, hv⟩ := Place.base_surjective (K := s.F i) base
  have hne : v ≠ w i := by
    intro heq
    have : base = none := hv.symm.trans ((congrArg Place.base heq).trans (hw i))
    simp [base] at this
  obtain ⟨T, hcard, hT⟩ := exists_parameters (hinf _ (hw i)) (hw i)
    ⟨v, hbase v hv, hne⟩ (τ i) (hq.nonneg i) hBi
  refine ⟨T, ?_, fun t ht => ?_⟩
  · exact Nat.cast_lt.mp <| (Nat.floor_le hBi).trans_lt <| (lt_add_one _).trans <|
      (add_one_le_exp _).trans_lt hcard
  obtain ⟨hp, hh⟩ := hT t ht
  have h : B i + Gauge.fieldLoss (s.F i) ≤ ε * s.H i := by
    unfold B
    linear_combination hloss
  refine ⟨{hp with cost := hp.cost.trans h}, ?_⟩
  rw [add_mul, add_mul]
  exact hh.trans (add_le_add (add_le_add h hCi) hDi)

end AbcDConjecture.Vojta.Unbounded.Switch.Stage
