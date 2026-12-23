/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import AbcDConjecture.Vojta.Unbounded.Transfer.NegligibleFieldCost
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Generic sequences for higher abc

This asymptotic bound compares the height of normalized tuples with their radical and the
relative ramification cost. The term `log (m + 1)` accounts for the archimedean error in
expressing the height using logarithmic differential wedges.
-/

namespace AbcDConjecture.Vojta.Unbounded.HigherAbc

open Filter

/-- For a generic sequence of normalized tuples in extensions of bounded relative degree with
negligible base-field cost and height tending to infinity, the height is eventually at most the
radical plus the relative ramification cost, up to an arbitrarily small multiple of the height
and the fixed archimedean error. Genericity means each nonzero polynomial in the `m` free
coordinates is eventually nonzero on the sequence. -/
@[expose] public def GenericBound : Prop :=
  ∀ {m : ℕ} {ι : Type} (u : Ultrafilter ι) (F E : ι → Type)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
    (a : ∀ i, Fin (m + 2) → E i),
    let H := fun i => tupleHeight (a i)
    (∃ b, ∀ i, Module.finrank (F i) (E i) ≤ b) →
    (∀ i, ∑ j, a i j = 0) →
    (∀ i j, a i j ≠ 0) →
    (∀ i, a i 0 = 1) →
    Tendsto H u atTop →
    NegligibleFieldCost u H F →
    (∀ Q : MvPolynomial (Fin m) ℚ, Q ≠ 0 →
      ∀ᶠ i in u, MvPolynomial.aeval (a i ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0) →
    ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in u, H i ≤ (radical (a i) + charge (F i) (E i)) +
        δ * H i + Real.log (m + 1)

end AbcDConjecture.Vojta.Unbounded.HigherAbc
