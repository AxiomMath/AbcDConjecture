/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Data
public import AbcDConjecture.ABC.Cost.FinalAssembly
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.ABC.HeightPrice.Spec
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.ABC.Cost.UpperRecovery
import AbcDConjecture.ABC.HeightPrice.Close
import AbcDConjecture.ABC.Cost.StackBoundApply
import AbcDConjecture.ABC.Cost.MarkedResult
import AbcDConjecture.ABC.Cost.TailResult
import AbcDConjecture.ABC.Cost.RestoreResult
import AbcDConjecture.ABC.Cost.FocusResult

/-!
# Incompatibility of transport and saving
-/

namespace AbcDConjecture.ABC.Cost

/-- A single price with menu and residue recovery over the given number field. -/
public theorem prices (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩

/-- Price jump at a single winning label
(Lemma `lem:price-jump` for effective abc in stack form). -/
public theorem price_jump : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation

/-- Transport and saving are incompatible. -/
public theorem no_transport : NoTransport :=
  noTransport_of prices boundSpec price_jump

end AbcDConjecture.ABC.Cost
