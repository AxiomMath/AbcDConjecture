/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.AppLE
public import AbcDConjecture.Transcendence.Geo.Proj.Chart
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Coordinates on the projective line

The relative projective line is the product with absolute projective space on `Fin 2`.
A morphism landing in a standard chart is determined by its base morphism and the
pullback of the single nonconstant ratio on that chart.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace AbcDConjecture.AlgebraicGeometry

/-- The projective line over a base scheme. -/
abbrev ProjectiveLine (S : Scheme.{0}) : Scheme.{0} := S ⨯ PSpace (Fin 2)

namespace ProjectiveLine

variable {S X Y : Scheme.{0}}

/-- Projection of the projective line to its base. -/
def π (S : Scheme.{0}) : ProjectiveLine S ⟶ S := prod.fst

instance instIsProperPi : IsProper (π S) := by
  unfold π
  infer_instance

instance instIsProjectivePi : IsProjective (π S) := by
  refine ⟨Fin 2, inferInstance, prod.snd, ?_⟩
  rw [π, prod.lift_fst_snd]
  infer_instance

/-- A morphism into the relative projective line is determined by its two projections. -/
lemma hom_ext {f g : X ⟶ ProjectiveLine S}
    (h : f ≫ π S = g ≫ π S) (h' : f ≫ prod.snd = g ≫ prod.snd) : f = g :=
  prod.hom_ext h h'

/-- The open on which the `i`-th homogeneous coordinate is nonvanishing. -/
abbrev chart (S : Scheme.{0}) (i : Fin 2) : (ProjectiveLine S).Opens :=
  PSpace.relChart S i

/-- A morphism lands in chart `i` if its preimage is the whole source. -/
def Lands (f : X ⟶ ProjectiveLine S) (i : Fin 2) : Prop :=
  ⊤ ≤ f ⁻¹ᵁ chart S i

variable {i : Fin 2}

lemma Lands.mem {f : X ⟶ ProjectiveLine S} (h : Lands f i) (x : X) : f x ∈ chart S i :=
  h (show x ∈ (⊤ : X.Opens) from trivial)

lemma Lands.comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) : Lands (g ≫ f) i :=
  fun x _ => h.mem (g x)

private lemma rev_ne (i : Fin 2) : i.rev ≠ i := by
  revert i
  decide

private lemma eq_rev_of_ne {i j : Fin 2} (h : j ≠ i) : j = i.rev := by
  revert i j
  decide

/-- Pullback of the chart's nonconstant ratio to a global section. -/
def Lands.coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) : Γ(X, ⊤) :=
  f.appLE _ _ h (PSpace.relRatio S i i.rev)

lemma Lands.coord_comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    (h.comp g).coord = g.appTop h.coord :=
  (Scheme.Hom.appLE_appTop_apply g f _ h _).symm

lemma Lands.ext {f g : X ⟶ ProjectiveLine S} (hf : Lands f i) (hg : Lands g i)
    (h : f ≫ π S = g ≫ π S) (c : hf.coord = hg.coord) : f = g := by
  refine PSpace.hom_ext_relChart i hf hg h fun j hj => ?_
  rw [eq_rev_of_ne hj]
  exact c

/-- A morphism to chart `i` specified by its base morphism and one global section. -/
def mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) : X ⟶ ProjectiveLine S :=
  AffineSpace.homOfVector f (fun _ : {j : Fin 2 // j ≠ i} => x) ≫ PSpace.ofAffine S i

private lemma lands_ofAffine (S : Scheme.{0}) (i : Fin 2) : Lands (PSpace.ofAffine S i) i :=
  (PSpace.preimage_ofAffine S i).ge

lemma lands_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) : Lands (mk i f x) i :=
  (lands_ofAffine S i).comp _

@[reassoc (attr := simp)]
lemma mk_π (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) : mk i f x ≫ π S = f := by
  rw [mk, π, Category.assoc, PSpace.ofAffine_fst, AffineSpace.homOfVector_over]

lemma coord_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) : (lands_mk i f x).coord = x := by
  have h : (lands_ofAffine S i).coord =
      AffineSpace.coord S (⟨i.rev, rev_ne i⟩ : {j : Fin 2 // j ≠ i}) :=
    PSpace.ofAffine_ratio S i ⟨i.rev, rev_ne i⟩
  change ((lands_ofAffine S i).comp (AffineSpace.homOfVector f (fun _ => x))).coord = x
  rw [Lands.coord_comp (lands_ofAffine S i), h, AffineSpace.homOfVector_appTop_coord]

lemma Lands.mk_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    mk i (f ≫ π S) h.coord = f :=
  (lands_mk ..).ext h (mk_π ..) (coord_mk ..)

@[reassoc]
lemma comp_mk (i : Fin 2) (g : Y ⟶ X) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    g ≫ mk i f x = mk i (g ≫ f) (g.appTop x) := by
  simp only [mk, ← Category.assoc, AffineSpace.comp_homOfVector, Function.comp_def]

lemma mk_inj (i : Fin 2) (f g : X ⟶ S) (x y : Γ(X, ⊤)) :
    mk i f x = mk i g y ↔ f = g ∧ x = y := by
  constructor
  · intro h
    refine ⟨(mk_π i f x).symm.trans ?_, ?_⟩
    · rw [h, mk_π]
    have coord_congr {a b : X ⟶ ProjectiveLine S} (e : a = b)
        (ha : Lands a i) (hb : Lands b i) : ha.coord = hb.coord := by
      subst b
      rfl
    simpa only [coord_mk] using coord_congr h (lands_mk i f x) (lands_mk i g y)
  · rintro ⟨rfl, rfl⟩
    rfl

end ProjectiveLine

end AbcDConjecture.AlgebraicGeometry
