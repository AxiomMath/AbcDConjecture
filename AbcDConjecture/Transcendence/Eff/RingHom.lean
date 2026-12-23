/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.QuotDefs
public import AbcDConjecture.Transcendence.Eff.Tactic

/-! # Basic RingHom eff rules

An effective ring homomorphism can be evaluated at a supplied input; conversely a uniform
evaluation procedure describes a ring homomorphism.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Effective

universe u v w

@[effect low] lemma ringHom_coe :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R]
          (S : Type v) [NonAssocSemiring S] [ERep S],
      INPUT f : R →+* S, getE (⇑f)) := by
  eff_intro _ _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma ringHom_id :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R], getE (RingHom.id R)) := by
  eff_intro _ _ _ (x, h)
  eff_apply h

@[effect] lemma ringHom_comp :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R]
          (S : Type v) [NonAssocSemiring S] [ERep S]
          (T : Type w) [NonAssocSemiring T] [ERep T],
      INPUT (f : R →+* S) (g : S →+* T), getE (g.comp f)) := by
  eff_intro _ _ _ _ _ _ _ _ _ f g x
  eff_change getE (g (f x))
  eff

end AbcDConjecture.Transcendence.Effective
