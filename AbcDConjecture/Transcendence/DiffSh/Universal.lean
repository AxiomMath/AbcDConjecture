/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.AssocSh
public import AbcDConjecture.Transcendence.Geo.Log.Diff
public import AbcDConjecture.Transcendence.Geo.Log.DiffSh
public import AbcDConjecture.Transcendence.Geo.Log.FormsSh
public import AbcDConjecture.Transcendence.Geo.Log.Ordinary
public import AbcDConjecture.Transcendence.Geo.Log.PrelogSh
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Generates
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
import AbcDConjecture.Transcendence.Geo.Log.Kaehler
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Universal property of the relative differential sheaf

For a strict map, the sheaf of relative log differentials represents ordinary
relative derivations. The log component is determined by the ordinary one and
vanishing on the base.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A} (D : DiffSh P) (N : ModSh A)

/-- A logarithmic sheaf derivation satisfying the relations of `D` at each stalk. -/
@[ext] structure Derivation where
  dx : A.sheets.Hom N.sheets
  dlog : P.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsDeriv (RingHom.id _) (dx p) (dlog p)

/-- A sheaf derivation satisfying the ordinary relations of `D` at each stalk. -/
@[ext] structure OrdinaryDerivation where
  dx : A.sheets.Hom N.sheets
  spec (p) : (D.stalk p).IsOrd (RingHom.id _) (dx p)

/-- The differential of a ring or log section, valued in the sheaf of one-forms. -/
def derivation : D.Derivation D.omega where
  dx := ⟨_, D.map_dx⟩
  dlog := ⟨_, D.map_dlog⟩
  spec p := (D.stalk p).isDeriv

variable {D N}

/-- Postcompose a logarithmic derivation with a module sheaf morphism. -/
def Derivation.postcomp {M : ModSh A} (δ : D.Derivation N) (f : N.Hom M) :
    D.Derivation M where
  dx := Sheets.Hom.comp ⟨_, f.good⟩ δ.dx
  dlog := Sheets.Hom.comp ⟨_, f.good⟩ δ.dlog
  spec p := (δ.spec p).map (f p)

/-- Forget the logarithmic component of a derivation. -/
def Derivation.ordinary (δ : D.Derivation N) : D.OrdinaryDerivation N :=
  ⟨δ.dx, fun p => (δ.spec p).isOrd⟩

variable {Y : Site} {B : RingSh Y} {Q : PrelogSh B}
  {f : Geom X Y} {a : RingSh.Map f B A} {φ : Q.Map P a}

/-- For a strict map, ordinary differentials generate the relative differential sheaf. -/
lemma generates_dx (h : φ.IsStrict) :
    (rel φ).omega.Generates A.sheets (fun p => ((rel φ).stalk p).dx) where
  good := (rel φ).map_dx
  span p := by
    refine top_unique (fun w hw => ?_)
    clear hw
    obtain ⟨w, rfl⟩ := (Diff.rel_ordinary_bijective (h p)).surjective w
    induction w using Diff.triv_induction with
    | dx a =>
      exact Submodule.subset_span ⟨a, (((rel φ).stalk p).ordinary_allows.omegaMap_dx a).symm⟩
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- For a strict map, morphisms out of the relative differential sheaf correspond
bijectively to ordinary relative derivations. -/
theorem ordinary_universal (h : φ.IsStrict) (N : ModSh A) :
    Function.Bijective (fun f : (rel φ).omega.Hom N =>
      ((rel φ).derivation.postcomp f).ordinary) := by
  constructor
  · intro f g e
    refine ModSh.Hom.ext (funext fun p =>
      (Submodule.linearMap_eq_iff_of_span_eq_top _ _ ((generates_dx h).span p)).mpr ?_)
    rintro ⟨_, x, rfl⟩
    exact congrArg (fun δ => δ.dx p x) e
  · intro δ
    choose τ d using fun p => Diff.IsOrd.rel_lift (δ.spec p) (h p)
    refine ⟨⟨fun p => (d p).lift, ?_⟩, ?_⟩
    · exact ((generates_dx h).map_iff N _).mpr fun _ _ k =>
        (δ.dx.map k).congr fun p _ => ((d p).lift_dx _).symm
    · ext p a
      exact (d p).lift_dx a

end AbcDConjecture.Transcendence.DiffSh
