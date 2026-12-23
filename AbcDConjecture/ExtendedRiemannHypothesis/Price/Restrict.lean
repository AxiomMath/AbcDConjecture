/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import AbcDConjecture.Transcendence.Tensor.Layout.Restrictions
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Field restriction of prices

A valuation-preserving field embedding pulls a price back by applying the embedding to
all tensor coefficients. Since field embeddings preserve the trivial absolute value,
a cold price can be restricted along any field embedding.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.ExtendedRiemannHypothesis

open AbcDConjecture.Transcendence.Tensor

variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

/-- Restriction along any valuation-preserving field embedding. -/
def Price.restrict (P : Price W v) (i : K →+* A)
    (h : ∀ x, v (i x) = w x) : Price W w where
  width_nonneg := P.width_nonneg
  width_singleton := P.width_singleton
  val L T := P.val L (i ∘ T)
  ultra x y := by
    simp only [← h, map_add]
    exact P.ultra _ _
  val_eq_bot := by simp [P.val_eq_bot, funext_iff]
  val_tmul L M T U := by
    rw [show i ∘ tmul T U = tmul (i ∘ T) (i ∘ U) from funext fun _ => map_mul i _ _,
      P.val_tmul]
  val_smul L c T := by
    rw [show i ∘ (c • T) = i c • (i ∘ T) from funext fun _ => map_mul i _ _,
      P.val_smul, h]
  mono_kernel hf hi hTU :=
    P.mono_kernel (Layout.Pure.hom hf i) (fun a => (h _).le.trans (hi a)) (by simp [hTU])
  direct := by
    intro X I _ _ s L T hs hL hT
    rw [show i ∘ (∑ j, T j) = ∑ j, i ∘ T j from funext (by simp)]
    apply P.direct hs hL
    intro a ha j k x y e hx hy
    exact hT a ha j k x y e (by simpa using hx) (by simpa using hy)

/-- Restriction of a cold price to any subfield. -/
def ColdPrice.restrict (P : ColdPrice A) (i : K →+* A) : ColdPrice K where
  toPrice := P.toPrice.restrict i (by
    classical
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [AbsoluteValue.trivial_apply ((map_ne_zero_iff i i.injective).mpr hx),
        AbsoluteValue.trivial_apply hx])
  hom L T _ ha := P.hom L (i ∘ T) ha

variable [Finite X]

lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl

end AbcDConjecture.ExtendedRiemannHypothesis
