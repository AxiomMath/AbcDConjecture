/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.PD.Smooth
import AbcDConjecture.Transcendence.Geo.Point.Limits
import AbcDConjecture.Transcendence.Geo.Smooth.Rdim

/-! # Pulling pairs -/

public section
open CategoryTheory AbcDConjecture _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X D U : SFT S} {Y E V : SFT T}
  {i : D ⟶ X} {j : U ⟶ X} {k : E ⟶ Y} {l : V ⟶ Y}

lemma range_cart_sq {P A B C : Scheme.{u}} {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ C} {d : B ⟶ C}
    (sq : IsPullback a b c d) : Set.range a = c ⁻¹' Set.range d := by
  simpa using Scheme.image_preimage_eq_of_isPullback sq.flip Set.univ

lemma TruePair.of_pullback (h : TruePair k l)
    {f : X.X ⟶ Y.X} {g : D.X ⟶ E.X} {p : U.X ⟶ V.X}
    (sq : IsPullback i.hom g f k.hom) (tq : IsPullback j.hom p f l.hom) :
    TruePair i j where
  closed := MorphismProperty.of_isPullback sq.flip h.closed
  openImm := MorphismProperty.of_isPullback tq.flip h.openImm
  range := by rw [range_cart_sq sq, range_cart_sq tq, h.range, Set.preimage_compl]

variable {d : ℕ} {u : S ⟶ T} {a : Cart u X Y} {b : Cart u D E} {c : Cart u U V}

lemma TruePair.of_cart (h : TruePair k l) (hc : b.Comm a i k) (ho : c.Comm a j l) :
    TruePair i j :=
  h.of_pullback hc.pb.flip ho.pb.flip

variable {X' D' U' : SFT S} {i' : D' ⟶ X'} {j' : U' ⟶ X'}

variable [IsLocallyNoetherian S] (W : X.X.Opens)

end AbcDConjecture.AlgebraicGeometry.SFT
