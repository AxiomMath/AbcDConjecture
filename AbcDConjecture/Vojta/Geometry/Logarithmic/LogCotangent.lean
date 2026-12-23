/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.Family
public import AbcDConjecture.Transcendence.Geo.Log.LogSch
public import AbcDConjecture.Transcendence.Geo.Log.Prelog
public import AbcDConjecture.Transcendence.Geo.Log.PrelogSh
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.VB
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Cotangent
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Monomial
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.LinearAlgebra.Basis.Defs
import AbcDConjecture.Transcendence.Geo.Log.Diff
import AbcDConjecture.Transcendence.Geo.Log.DiffSh
import AbcDConjecture.Transcendence.Geo.Log.FormsSh
import AbcDConjecture.Transcendence.Geo.Log.SNCBundle
import AbcDConjecture.Transcendence.Geo.Log.TopPrelog
import AbcDConjecture.Transcendence.Geo.QC.Finite
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings

/-!
# Logarithmic cotangent bundle on an SNC pair

The divisorial log structure gives the inclusion of ordinary differentials and pullback
of logarithmic differentials. Logarithmic coordinates supply local bases on an SNC pair.
-/

@[expose] public noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom

namespace AbcDConjecture.Vojta.Geometry.logCotangent

open LogSch

variable {X Y S : Scheme.{0}} {x : X} {f : X ⟶ S} {D : Set X}

abbrev family (f : X ⟶ S) (D : Set X) : LogFam (units S) :=
  ⟨_, (divisorial X Dᶜ).toUnits f⟩

abbrev MonoidAt (D : Set X) (x : X) := (boundaryStalk D x).M

abbrev α (D : Set X) (x : X) : MonoidAt D x →* X.presheaf.stalk x :=
  (boundaryStalk D x).α

section

variable (f D)

/-- Ordinary differentiation valued in the logarithmic cotangent stalk. -/
def dx (f : X ⟶ S) (D : Set X) (x : X) : X.presheaf.stalk x →+ logCotangent f D x :=
  ((family f D).diff.stalk x).dx

/-- Logarithmic differentiation of a germ of the divisorial log structure. -/
def dlog (f : X ⟶ S) (D : Set X) (x : X) : MonoidAt D x → logCotangent f D x :=
  ((family f D).diff.stalk x).dlog

lemma dx_α (m : MonoidAt D x) : dx f D x (α D x m) = α D x m • dlog f D x m :=
  ((family f D).diff.stalk x).dx_α m

lemma regAt_dlog {m : (boundaryLog D).Raw} (h : (boundaryLog D).RegAt x m) :
    (logCotangent f D).RegAt x (fun y => dlog f D y (m y)) :=
  (family f D).diff.map_dlog.regAt h

abbrev familyForget (f : X ⟶ S) (D : Set X) :
    (family f D).Map (cotangent.family f) (𝟙 _) :=
  ⟨(divisorial X Dᶜ).toUnits (𝟙 X), toUnits_ext ((Category.id_comp f).trans
    (Category.comp_id _).symm)⟩

/-- The natural map from ordinary to logarithmic differentials. -/
def inclusion (f : X ⟶ S) (D : Set X) :
    ModSh.Map (map𝒪 (𝟙 X)) (cotangent f) (logCotangent f D) :=
  (familyForget f D).allows.omegaMap

lemma inclusion_dx (x : X) (a : X.presheaf.stalk x) :
    (inclusion f D) x (cotangent.dx f x a) = dx f D x a :=
  (((familyForget f D).allows x).omegaMap_dx a).trans <|
    congrArg (dx f D x) (DFunLike.congr_fun (id_stalkMapAt x) a)

end

section

variable {p : Y ⟶ X} {g : Y ⟶ S} {E : Set Y}

abbrev familyMap (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    (family g E).Map (family f D) (𝟙 _) :=
  ⟨divisorialMap p s, toUnits_ext (w.trans (Category.comp_id _).symm)⟩

/-- Pullback of logarithmic differentials for a map preserving boundary complements. -/
def mapOver (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ModSh.Map p.map𝒪 (logCotangent f D) (logCotangent g E) :=
  (familyMap w s).allows.omegaMap

lemma mapOver_dx (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (a : X.presheaf.stalk (p y)) :
    (mapOver w s) y (dx f D (p y) a) = dx g E y ((p.stalkMap y).hom a) :=
  ((familyMap w s).allows y).omegaMap_dx a

end

variable {k : Type} [Field k] {π : X ⟶ Spec (.of k)} {ι : Type} [Fintype ι]
  {z : ι → X.presheaf.stalk x}

lemma exists_log_raw (h : NC π D) (c : IsLogChart π D x z) :
    ∃ m : ι → (boundaryLog D).Raw, (∀ i, (boundaryLog D).RegAt x (m i)) ∧
      (fun i => α D x (m i x)) = z := by
  obtain ⟨l, _, e⟩ := c.freeGenerators h
  choose m hm he using fun i => (boundaryLog D).exists_regAt (l i)
  exact ⟨m, hm, funext fun i => (congrArg (α D x) (he i)).trans (e i)⟩

/-- The logarithmic differentials of the free log coordinates form a stalk basis. -/
lemma exists_basis (h : NC π D) (m : ι → MonoidAt D x)
    (c : IsLogChart π D x (α D x ∘ m)) :
    ∃ b : Module.Basis ι (X.presheaf.stalk x) (logCotangent π D x),
      ∀ i, b i = dlog π D x (m i) := by
  obtain ⟨l, hl, e⟩ := c.freeGenerators h
  obtain rfl : l = m := funext fun i => Subtype.ext (e i)
  let f := Equiv.sumEmpty ι Empty
  have hz : π.Chart x (Sum.elim (α D x ∘ l) Empty.elim) := by
    convert c.chart.reindex f using 1
    funext i
    cases i with
    | inl => rfl
    | inr i => cases i
  let b := (family π D).freeBasis (trivialAt_units _ _) hl hz
  exact ⟨b.reindex f, fun i =>
    (Module.Basis.reindex_apply b f i).trans
      ((family π D).freeBasis_apply (trivialAt_units _ _) hl hz _)⟩

/-- On an SNC pair of constant relative dimension, the log cotangent module is a vector
bundle of that rank. -/
lemma vb {n : ℕ} (h : SNC π D) (hn : ∀ x, π.rdim x = n) :
    (logCotangent π D).VBOfRank n := by
  intro x
  obtain ⟨z, c⟩ := h.exists_logChart x (hn x)
  obtain ⟨m, hm, rfl⟩ := exists_log_raw h.nc c
  refine ModSh.freeAt_iff_basis.mpr ⟨_, fun i => regAt_dlog π D (hm i), ?_⟩
  filter_upwards [c.eventually (fun i y => α D y (m i y))
    (fun i => X.regAt_𝒪.mp (PrelogSh.raw_regAt (hm i))) h.nc.isCartier] with y hy
  exact exists_basis h.nc (fun i => m i y) hy

end AbcDConjecture.Vojta.Geometry.logCotangent
