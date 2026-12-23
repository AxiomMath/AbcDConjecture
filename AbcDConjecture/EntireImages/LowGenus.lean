/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.EntireImages.CubicImage
public import AbcDConjecture.EntireImages.RegularComp
public import AbcDConjecture.EntireImages.Sphere

/-! # Entire images of rational and elliptic projective curves -/

public section

namespace AbcDConjecture.EntireImages

/-- The entire-parametrization step in Remark 8.2. The image of a projective normalization
map from the line or a nonsingular Weierstrass cubic is an entire image. In particular the
image need not be smooth. -/
theorem exists_entire_low_genus (ι : Type*) :
    (∀ g : Projectivization ℂ (Fin 2 → ℂ) → Projectivization ℂ (ι → ℂ),
      IsChartRegularOn g Set.univ → ∃ f : ℂ → Projectivization ℂ (ι → ℂ),
        Green.IsHolomorphicCurve f ∧ Set.range f = Set.range g) ∧
    (∀ (a b : ℂ), a ^ 3 ≠ 27 * b ^ 2 →
      ∀ g : Projectivization ℂ (Fin 3 → ℂ) → Projectivization ℂ (ι → ℂ),
        IsChartRegularOn g (shortCubic a b) → ∃ f : ℂ → Projectivization ℂ (ι → ℂ),
          Green.IsHolomorphicCurve f ∧ Set.range f = g '' shortCubic a b) := by
  constructor
  · intro g hg
    obtain ⟨f, hf, hsurj⟩ := exists_entire_sphere
    exact ⟨g ∘ f, hg.comp hf (Set.subset_univ _), by
      rw [Set.range_comp, hsurj.range_eq, Set.image_univ]⟩
  · intro a b hab g hg
    obtain ⟨f, hf, hS⟩ := exists_entire_shortCubic a b hab
    exact ⟨g ∘ f, hg.comp hf hS.le, by rw [Set.range_comp, hS]⟩

end AbcDConjecture.EntireImages
