/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Vec
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.FiniteType
import AbcDConjecture.Transcendence.Exponential.Probe.Primes
import AbcDConjecture.Transcendence.Shared.PadicSpread
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.WittVector.Compare

/-!
# Specialization to truncated Witt rings

A finitely generated characteristic-zero ring maps to truncated Witt rings of prime
fields for arbitrarily large primes. We first specialize to p-adic integers at
primes admitting a p-adic embedding of a number field.
-/

namespace AbcDConjecture.ABC.Witt

open Filter

attribute [local instance] instFactPrimeValNat

/-- Arbitrarily large primes where a given number field embeds in `ℚ_[p]`. -/
private theorem frequently_embeds (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ᶠ p : Nat.Primes in cofinite, Nonempty (K →+* ℚ_[p]) := by
  have hw := Transcendence.Exponential.Probe.Windows.assemblyStep K 0
  -- Choose a prime window beyond the logarithms of the primes in any putative finite set.
  apply frequently_cofinite_iff_infinite.mpr
  intro hfin
  obtain ⟨b, hb⟩ := (hfin.image fun p : Nat.Primes ↦ Real.log p.val).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨_, ⟨S, hS, good⟩, hs⟩ := (hw.and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by simpa using hS)
  exact hn.not_ge ((Nat.cast_le.mpr hs).trans
    ((good p hp).1.1.trans (hb ⟨p, (good p hp).2, rfl⟩)))

/-- A ring finitely generated over `ℤ` and of characteristic zero admits
maps to the truncated Witt ring of `𝔽ₚ` for arbitrarily large primes. -/
public theorem frequently_witt (R : Type*) [CommRing R] [Algebra ℤ R]
    [Algebra.FiniteType ℤ R] [CharZero R] (s : ℕ) :
    ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime, Nonempty (R →+* W p s (ZMod p)) := by
  obtain ⟨K, _, h⟩ := Transcendence.exists_padic_specialization R
  apply Transcendence.primes_tendsto.frequently
  refine ((frequently_embeds K).and_eventually h).mono ?_
  rintro p ⟨⟨ψ⟩, hp⟩
  obtain ⟨φ⟩ := hp ψ
  exact ⟨inferInstance, ⟨W.ofFull.comp ((WittVector.fromPadicInt _).comp φ)⟩⟩

end AbcDConjecture.ABC.Witt
