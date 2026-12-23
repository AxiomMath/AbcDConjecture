/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.An.Eval
public import Mathlib.Topology.SeparatedMap
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Separated implies separated

And dually, open diagonal implies local injectivity. Also pullbacks as topological pullbacks.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open Filter Topology AbcDConjecture.Transcendence.Analytic
open _root_.CategoryTheory _root_.CategoryTheory.Limits

namespace AlgebraicGeometry

variable {P X Y S : Scheme.{0}}

section Pullback
variable {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

/-- Points of a scheme pullback as the topological pullback. -/
def _root_.AbcDConjecture.CategoryTheory.IsPullback.ptHomeomorph :
    P.pt ℂ ≃ₜ Function.Pullback (f.pt : X.pt ℂ → _) g.pt :=
  h.isEmbedding_pt.toHomeomorph.trans (.setCongr h.range_pt)

theorem _root_.AbcDConjecture.CategoryTheory.IsPullback.ptHomeomorph_val (z : P.pt ℂ) :
    (h.ptHomeomorph z).1 = (a.pt z, b.pt z) := rfl

variable {k : Reg}

end Pullback

namespace Scheme.Hom

variable (f : X ⟶ Y) {π : X ⟶ S} {π' : Y ⟶ S} {s : S.pt ℂ}

theorem toPullbackDiag_pt :
    toPullbackDiag (f.pt : X.pt ℂ → _) =
      (IsPullback.of_hasPullback f f).ptHomeomorph ∘ (pullback.diagonal f).pt := by
  funext x
  apply Subtype.ext
  simp only [Function.comp_apply, AbcDConjecture.CategoryTheory.IsPullback.ptHomeomorph_val,
    ← pt.pt_comp, pullback.diagonal_fst, pullback.diagonal_snd, pt.pt_id]
  rfl

section
variable [AlgebraicGeometry.IsSeparated f]

theorem isSeparatedMap_pt : IsSeparatedMap (f.pt : X.pt ℂ → _) := by
  rw [isSeparatedMap_iff_isClosedEmbedding, toPullbackDiag_pt]
  exact (Homeomorph.isClosedEmbedding _).comp (isClosedEmbedding_pt _)

instance t2Space_an (y : Y.pt ℂ) : T2Space (f.An y) where
  t2 x x' := f.isSeparatedMap_pt.comp_right continuous_subtype_val Subtype.val_injective x x'
    (x.2.trans x'.2.symm)

end

instance _root_.AbcDConjecture.AlgebraicGeometry.Scheme.pt.t2Space [Scheme.IsSeparated X] :
    T2Space (X.pt ℂ) where
  t2 x x' := (terminal.from X).isSeparatedMap_pt x x' (pt.ext (Subsingleton.elim ..))

end Scheme.Hom
end AlgebraicGeometry

end AbcDConjecture
