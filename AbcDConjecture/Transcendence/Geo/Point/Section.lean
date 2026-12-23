/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Yoneda
public import AbcDConjecture.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Rational points / sections

`X.ratPt` on `SchFT R` uses `Sp.pt (RingHom.id R)`.
`sectionEquiv` identifies these with sections.
`Cart.ratEquiv` identifies rational points of a base change
with the fiber of points over `Sp.pt f`.

For algebraically closed fields we translate the closed point
bijection to this `SFT` language, with consequences like detecting
factorization into a closed subscheme on rational points.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open _root_.CategoryTheory

namespace AlgebraicGeometry

universe u

namespace SFT

section

variable {R A : Type u} [CommRing R] [CommRing A]
variable {X Y : SchFT R}

/-- R-valued points over R. -/
abbrev ratPt (X : SchFT R) := X.pt (Sp.pt (.id R))

/-- Rational points as sections. -/
def sectionEquiv (X : SchFT R) : X.ratPt ≃ (base (Sp R) ⟶ X) where
  toFun x := ⟨x.val.hom, (congrArg Scheme.pt.hom x.property).trans Sp.map_id⟩
  invFun s := ⟨⟨s.hom⟩, Scheme.pt.ext (s.over.trans Sp.map_id.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma sectionEquiv_hom (x : X.ratPt) :
    (X.sectionEquiv x).hom = x.val.hom := rfl

@[simp] lemma sectionEquiv_pt (f : X ⟶ Y) (x : X.ratPt) :
    Y.sectionEquiv (f.pt x) = X.sectionEquiv x ≫ f := rfl

@[simp] lemma pt_sectionEquiv (x : X.ratPt) (b : (base (Sp R)).ratPt) :
    (X.sectionEquiv x).pt b = x := by
  apply X.sectionEquiv.injective
  rw [sectionEquiv_pt, Subsingleton.elim ((base _).sectionEquiv b) (𝟙 _), Category.id_comp]

namespace Cart

variable {f : R →+* A} {X' Y' : SchFT A}

/-- Rational points of the base change. -/
def ratEquiv (a : Cart (Sp.map f) X' X) : X'.ratPt ≃ X.pt (Sp.pt f) :=
  a.ptEquiv' (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])

end Cart

end

variable {k : Type u} [Field k] {X Y : SchFT k}

variable [IsAlgClosed k]

end SFT

open _root_.CategoryTheory.Limits

lemma IsClosedImmersion.exists_lift_of_reduced {X Y Z : Scheme.{u}}
    [IsReduced X] (f : X ⟶ Z) (i : Y ⟶ Z) [IsClosedImmersion i]
    (h : Set.range f ⊆ Set.range i) :
    ∃ g : X ⟶ Y, g ≫ i = f := by
  have : Surjective (pullback.fst f i) :=
    ⟨fun x => by
      rw [← Set.mem_range, Scheme.Pullback.range_fst]
      exact h (Set.mem_range_self x)⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst f i)
  exact ⟨inv (pullback.fst f i) ≫ pullback.snd f i, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

end AlgebraicGeometry

end AbcDConjecture
