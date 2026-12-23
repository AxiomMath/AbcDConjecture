/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Pointwise
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Soft

/-!
# Ultralimits of cold plane prices

The compactness theorem for prices of fixed width also preserves position homogeneity,
since positive scaling is continuous on the real line with bottom.
-/

public section

namespace AbcDConjecture.ExtendedRiemannHypothesis.Price.Model

variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]
    {φ : ∀ i, A → F i}

theorem cold_limit {u : Ultrafilter I} (m : Model u φ) (P : ∀ i, ColdPrice (F i)) :
    ∃ Q : ColdPrice A, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  obtain ⟨Q, hQ⟩ := m.price_limit m.tracks_triv fun i => (P i).toPrice
  refine ⟨⟨Q, ?_⟩, hQ⟩
  intro X _ L T a ha
  exact tendsto_nhds_unique_of_eventuallyEq (hQ _ T)
    (((continuous_scaleBot ha).tendsto _).comp (hQ L T))
    (.of_forall fun i => (P i).hom _ _ ha)

end AbcDConjecture.ExtendedRiemannHypothesis.Price.Model
