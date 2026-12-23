/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.EntireImages.LatticeCubic
public import AbcDConjecture.EntireImages.Matching

/-! # Every nonsingular complex short cubic is an entire image -/

public section

namespace AbcDConjecture.EntireImages

/-- For a smooth cubic over `ℂ` no choice of lattice or period data is required. -/
theorem exists_entire_shortCubic (a b : ℂ) (hab : a ^ 3 ≠ 27 * b ^ 2) :
    ∃ f : ℂ → Projectivization ℂ (Fin 3 → ℂ),
      Green.IsHolomorphicCurve f ∧ Set.range f = shortCubic a b := by
  obtain ⟨L, u, hu, rfl, rfl⟩ := exists_matching_periodPair a b hab
  exact exists_entire_latticeCubic L u hu

end AbcDConjecture.EntireImages
