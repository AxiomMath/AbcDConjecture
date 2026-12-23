/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Adelic.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Filter.Cofinite

/-!
# Heights and radical comparisons on curves

In the radical comparison, `marks qbar x ⊆ marks qbar y ∪ D.support` compares the supports
of poles and zeros of coordinate ratios. The fields must contain the evaluations of a finite set of
rational functions at the point; `res_mem` lets one reduce to evaluating given generators.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)

open AbcDConjecture.Transcendence.Arith Filter

/-- Global identities and comparison estimates for heights on curve divisors. -/
class HeightMachine : Prop where

  divHt_nonneg {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F] (P : Place qbar F)
      {D : Divisor qbar F} (hD : 0 ≤ D) :
    0 ≤ divHt P D

  divHt_lineDiv {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
      {ι : Type} [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ C, ∀ P : Place qbar F,
      |divHt P (lineDiv qbar x) - projectiveHeight (fun i ↦ P.res (x i))| ≤ C

  divHt_poles {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F] (x : F) :
    ∃ C, ∀ P : Place qbar F, |divHt P (poles x) - NumberField.absLogHeight₁ (P.res x)| ≤ C

  divHt_divs {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F] (x : F) :
    ∃ C, ∀ P : Place qbar F, |divHt P (divs x)| ≤ C

  divHt_equiv {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
      (σ : F ≃ₐ[qbar] F) (j : Place qbar F ≃ Place qbar F)
      (hord : ∀ P x, (j P).ord x = P.ord (σ x))
      (hres : ∀ P x, (j P).res x = P.res (σ x))
      (D D' : Divisor qbar F) (hD : ∀ P, D' P = D (j P)) :
    ∃ C, ∀ P : Place qbar F, |divHt (j P) D - divHt P D'| ≤ C

  divHt_lower {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
      {ι : Type} [Fintype ι] (D : ι → Divisor qbar F) (c : ι → ℝ)
      (hD : 0 < ∑ i, c i * deg (D i)) :
    ∃ C, ∀ P : Place qbar F, C ≤ ∑ i, c i * divHt P (D i)

  rad_compare {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor qbar F) (hD : 0 ≤ D) (hs : marks qbar x ⊆ marks qbar y ∪ D.support) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place qbar F in cofinite,
      ∀ (E : IntermediateField ℚ qbar) [NumberField E], (∀ z ∈ s, P.res z ∈ E) →
      rad E (fun i ↦ P.res (x i)) ≤ rad E (fun i ↦ P.res (y i)) + divHt P D + C

  rad_compare_save {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
      {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]
      (x : ι → F) (y : κ → F) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
      (D : Divisor qbar F) (hD : 0 ≤ D) (hs : marks qbar x ⊆ marks qbar y ∪ D.support)
      (p : Nat.Primes) (z : F) (m : ℕ) (hm : 0 < m) (hz : poles z ≤ m • D) :
    ∃ (s : Finset F) (C : ℝ), ∀ᶠ P : Place qbar F in cofinite,
      ∀ (E : IntermediateField ℚ qbar) [NumberField E], (∀ a ∈ s, P.res a ∈ E) → ∀ M : ℝ,
      (∀ v : Emb qbar, v.base = some p → M ≤ Real.log (v.abv (P.res z))) →
      rad E (fun i ↦ P.res (x i)) ≤ rad E (fun i ↦ P.res (y i)) + divHt P D - M / m + C

  res_mem {F : Type} [Field F] [Algebra qbar F] [IsCurve qbar F]
      (S : Set F) (hS : IntermediateField.adjoin qbar S = ⊤)
      (s : Finset F) :
    ∃ E₀ : IntermediateField ℚ qbar, NumberField E₀ ∧
      ∀ᶠ P : Place qbar F in cofinite, ∀ E ≥ E₀, (∀ x ∈ S, P.res x ∈ E) → ∀ x ∈ s, P.res x ∈ E

export HeightMachine (divHt_nonneg divHt_lineDiv divHt_poles divHt_divs divHt_equiv divHt_lower
  rad_compare rad_compare_save)

end AbcDConjecture.Vojta.Unbounded.Four
