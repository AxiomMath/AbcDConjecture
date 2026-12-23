/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Effective.AlgebraicCodeSpecification
public import AbcDConjecture.Transcendence.Eff.Exact
public import AbcDConjecture.Transcendence.Geo.SA.EffEnum
import AbcDConjecture.Transcendence.Eff.DecoderProperties
import AbcDConjecture.Transcendence.Eff.Search
import AbcDConjecture.Transcendence.Effective.StandardCode
import AbcDConjecture.Transcendence.Geo.SA.EffBasic

/-! # Computable normalization of real algebraic codes

Searches for an isolating code, using semialgebraic decision to verify the represented root.
-/

public section

namespace AbcDConjecture.Transcendence.Effective

theorem AlgNormalization.assemblyStep [ESATheory] : AlgNormalization where
  decode := decodeAlg_graph
  normalize := by
    apply (can_iff_computable (Spec := fun z z' => decodeAlg z' = decodeAlg z ∧
      ∀ y : ℝ, z'.describes y ↔ y = (decodeAlg z : ℝ))).mp
    eff_intro z
    eff_search
    · obtain ⟨z', h⟩ := exists_describes (decodeAlg z)
      refine ⟨z', Eq.symm (Subtype.ext ?_), h⟩
      have hu : ∃! y, z'.describes y := ⟨_, (h _).mpr rfl, fun x => (h x).mp⟩
      exact (decodeAlg_graph ..).mpr ⟨fun _ => (h _).mpr rfl, fun a => (a hu).elim⟩
    · eff
    · eff_intro z'
      eff_apply can_semi_of_decide
      rw [Subtype.ext_iff]
      eff_apply esa.decide
      esa_eff

end AbcDConjecture.Transcendence.Effective
