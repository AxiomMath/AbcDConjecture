/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Operations
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Scalar
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Height.NumberField

/-!
# Degree and height bounds for roots

Also local bounds in arbitrary normed fields.
-/

public section
noncomputable section

namespace AbcDConjecture.Transcendence.Arith

open Real Polynomial
open NumberField (absLogHeight₁)

/-! ## Local bounds -/

variable {K ι : Type*} [Field K] {P : K[X]}

/-! ## Height -/

variable [CharZero K]

/-! ## Degree -/

open IntermediateField

/-! ## Height of a polynomial in terms of its roots -/

/-! ## Combining fields -/

lemma finrank_iSup_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    (s : Finset ι) (f : ι → IntermediateField F L) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∏ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he : ⨆ i ∈ (∅ : Finset ι), f i = ⊥ :=
      bot_unique (iSup₂_le fun i hi ↦ (Finset.notMem_empty i hi).elim)
    rw [he]
    simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.iSup_insert]
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ih)

variable [Algebra.IsAlgebraic ℚ K]

end AbcDConjecture.Transcendence.Arith
