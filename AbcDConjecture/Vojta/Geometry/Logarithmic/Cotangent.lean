/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.JacobianScalar
public import AbcDConjecture.Transcendence.Geo.Log.VB
public import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Transcendence.Geo.QC.BaseChangeExact

/-! # Cotangent bundle
-/

@[expose] public section
noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence

namespace AbcDConjecture.Vojta.Geometry.cotangent

variable {X Y S T : Scheme.{0}} {f : X ⟶ S}

open LogSch

abbrev family (f : X ⟶ S) : LogFam (units S) :=
  ⟨_, unitsMap f⟩

def dx (f : X ⟶ S) (x : X) : X.presheaf.stalk x →+ cotangent f x :=
  ((family f).diff.stalk x).dx

lemma dx_rel (f : X ⟶ S) (x : X) (a : S.presheaf.stalk (f x)) :
    dx f x ((f.stalkMap x).hom a) = 0 :=
  Diff.rel_dx ((unitsMap f).log.stalk x) a

lemma regAt_dx (f : X ⟶ S) {x : X} {s : X.Raw} (h : X.RegAt x s) :
    (cotangent f).RegAt x (fun y => dx f y (s y)) :=
  (family f).diff.map_dx.regAt (X.regAt_𝒪.mpr h)

lemma vb {n : ℕ} [Smooth f] (hf : ∀ x, f.rdim x = n) : (cotangent f).VBOfRank n := by
  intro x
  rw [← hf x]
  exact (family f).freeAt_of_strict (Filter.Eventually.of_forall <| unitsMap_strict f)
    (f.smoothAt x)

variable {x : X} {ι : Type*} {z : ι → X.presheaf.stalk x}

def basis (h : f.Chart x z) : Module.Basis ι (X.presheaf.stalk x) (cotangent f x) :=
  (family f).strictBasis (unitsMap_strict f x) h

lemma basis_apply (h : f.Chart x z) (i) : basis h i = dx f x (z i) :=
  (family f).strictBasis_apply (unitsMap_strict f x) h i

variable {p : Y ⟶ X} {q : T ⟶ S}

section

variable {g : Y ⟶ T}

abbrev familyMap (w : p ≫ f = g ≫ q) : (family g).Map (family f) (unitsMap q) :=
  ⟨unitsMap p, toUnits_ext w⟩

def mapSquare (w : p ≫ f = g ≫ q) :
    ModSh.Map p.map𝒪 (cotangent f) (cotangent g) :=
  (familyMap w).allows.omegaMap

lemma mapSquare_dx (w : p ≫ f = g ≫ q) (y : Y) (a : X.presheaf.stalk (p y)) :
    (mapSquare w) y (dx f (p y) a) = dx g y ((p.stalkMap y).hom a) :=
  ((familyMap w).allows y).omegaMap_dx a

lemma isBC_of_chart (w : p ≫ f = g ≫ q) {y : Y} {z : ι → X.presheaf.stalk (p y)}
    (hf : f.Chart (p y) z) (hg : g.Chart y ((p.stalkMap y).hom ∘ z)) :
    IsBC ((p.stalkMap y).hom) ((mapSquare w) y) :=
  IsBC.of_basis (basis hf) (basis hg) _ fun i => by
    rw [basis_apply, basis_apply, mapSquare_dx]; rfl

lemma isBC_mapSquare [Smooth f] (sq : IsPullback p g f q) : (mapSquare sq.w).IsBC := by
  intro y
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (h.baseChange sq)

end

variable {g : Y ⟶ S}

def mapOver (w : p ≫ f = g) : ModSh.Map p.map𝒪 (cotangent f) (cotangent g) :=
  mapSquare (w.trans (Category.comp_id _).symm)

lemma mapOver_dx (w : p ≫ f = g) (y : Y) (a : X.presheaf.stalk (p y)) :
    (mapOver w) y (dx f (p y) a) = dx g y ((p.stalkMap y).hom a) :=
  mapSquare_dx _ _ _

lemma isBC_of_etaleAt [Smooth f] (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsBC ((p.stalkMap y).hom) ((mapOver w) y) := by
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (w ▸ h.precomp hp)

lemma isBC_mapOver [Smooth f] [Etale p] (w : p ≫ f = g) : (mapOver w).IsBC :=
  fun y => isBC_of_etaleAt w (p.etaleAt y)

end AbcDConjecture.Vojta.Geometry.cotangent
