/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.HBCExact
public import AbcDConjecture.Transcendence.Geo.ModSh.BC
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.QC.Devissage
public import AbcDConjecture.Transcendence.Geo.QC.Scalar
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Cohomological finiteness and base change

For a projective morphism over an affine Noetherian base, cohomology of coherent sheaves is finite
over the base. The finiteness statement for hypercohomology includes bounded complexes with
finitely presented terms or cohomology sheaves and the case of truncations. Flat base change is
expressed by `FlatComparison`; `Comparison` allows a general dévissage predicate for derived base
change.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

universe u v

section General

variable {S T : Site.{0}} {f : Geom T S}
variable {R : RingSh S} {L : RingSh T}
variable {A B : Type*} [CommRing A] [CommRing B]

variable {C : CxSh.{0, u} S} {D : CxSh.{0, v} T}

namespace QC

/-- Compatible action with property `Q`. -/
def HasAction (α : A →+* R.Sections) (Q : ModSh R → Prop)
    (F : AbSh S) [F.Scalar A] : Prop :=
  ∃ a : F.Action R, a.InducesScalar α ∧ Q a.modSh

lemma HasAction.reduce {α : A →+* R.Sections} {Q : ModSh R → Prop}
    {F : AbSh S} [F.Scalar A] (ha : HasAction α Q F)
    (P : (F : AbSh S) → [F.Scalar A] → Prop)
    (h : ∀ {M}, Q M → @P M.ab (M.scalar α)) :
    P F := by
  obtain ⟨a,e,hq⟩ := ha
  rw [e.eq]
  exact h hq

/-- The cohomology finiteness property for `Q`-modules. -/
def FiniteFor (α : A →+* R.Sections) (Q : ModSh R → Prop) : Prop :=
  ∀ {M}, Q M →
    letI := M.scalar α
    M.ab.IsHFinite A

namespace FiniteFor

variable {α : A →+* R.Sections} {Q : ModSh.{0, _, u} R → Prop}
variable (h : FiniteFor α Q)
include h

lemma finite_H {M} (hm : Q M) (i : ℤ) :
    letI := M.scalar α
    Module.Finite A (M.H i) :=
  letI := M.scalar α
  (h hm).finite i

lemma sections {M} (hm : Q M) :
    letI := Module.compHom M.Sections α
    Module.Finite A M.Sections :=
  letI := Module.compHom M.Sections α
  letI := M.scalar α
  have := h.finite_H hm 0
  Module.Finite.equiv (M.hZeroLinear α).symm

lemma ab {F : AbSh S} [F.Scalar A] (ha : HasAction α Q F) : F.IsHFinite A :=
  ha.reduce (fun F _ => F.IsHFinite A) h

variable [C.Scalar A] [IsNoetherianRing A]

lemma terms (b : C.Bounded) (ha : ∀ i, HasAction α Q (C.term i)) :
    C.Rsections.IsHFinite A :=
  CxSh.isHFinite_terms b (fun i => h.ab (ha i))

lemma cut (b : C.BoundedAbove) (n : ℤ) (ha : ∀ i ≥ n, HasAction α Q (C.term i)) :
    (C.cut n).cx.Rsections.IsHFinite A :=
  CxSh.isHFinite_cut b n (fun i e => h.ab (ha i e))

end FiniteFor

variable {F : AbSh.{0, u} S} {G : AbSh.{0, v} T}

/-- The base-change condition on a sheaf map with a property `Q` on the source modules, such as
quasi-coherence. -/
def MatchPull (φ : RingSh.Map f R L)
    (α : A →+* R.Sections) (β : B →+* L.Sections)
    (Q : ModSh R → Prop) [F.Scalar A] [G.Scalar B]
    (g : (f.pullAb F).Hom G) : Prop :=
  ∃ a : F.Action R, ∃ b : G.Action L, a.InducesScalar α ∧ b.InducesScalar β ∧
    Q a.modSh ∧ a.IsPull b φ g

variable {σ : A →+* B} {φ : RingSh.Map f R L}
variable {α : A →+* R.Sections} {β : B →+* L.Sections}
variable {Q : ModSh.{0, _, u} R → Prop}
variable {M : ModSh.{0, _, u} R} {N : ModSh.{0, _, v} L}

variable [F.Scalar A] [G.Scalar B] {g : (f.pullAb F).Hom G}

namespace MatchPull

variable (h : MatchPull φ α β Q g)
include h

lemma source : HasAction α Q F :=
  let ⟨a,_,ha,_,hq,_⟩ := h
  ⟨a, ha, hq⟩

lemma mono {Q' : ModSh R → Prop} (e : ∀ M, Q M → Q' M) :
    MatchPull φ α β Q' g :=
  let ⟨a,b,ha,hb,hq,hp⟩ := h
  ⟨a, b, ha, hb, e _ hq, hp⟩

lemma semi (hφ : φ.LiesOver σ α β) : g.Semilinear σ :=
  let ⟨_,_,ha,hb,_,hp⟩ := h
  hp.isMap.semilinear hφ ha hb

lemma subsingleton (p : T.pt) (z : Subsingleton (F.stalk (f p))) :
    Subsingleton (G.stalk p) :=
  let ⟨a,_,_,_,_,hp⟩ := h
  haveI : Subsingleton (a.modSh (f p)) := z
  (hp p).subsingleton_target

lemma reduce
    (P : (F : AbSh S) → (G : AbSh T) → [F.Scalar A] → [G.Scalar B] →
      (f.pullAb F).Hom G → Prop)
    (e : ∀ {M N} (g : ModSh.Map φ M N), Q M → g.IsBC →
      @P M.ab N.ab (M.scalar α) (N.scalar β) g.ab) :
    P F G g := by
  obtain ⟨a,b,ha,hb,hq,hp⟩ := h
  rw [ha.eq, hb.eq]
  exact e hp.isMap.map hq hp.map_isBC

end MatchPull

/-- Comparison property for Q-modules, relative to a dévissage predicate
(e.g. cohomological base change for flat σ, or derived base change).
Includes compatibility of scalar maps.
-/
structure Comparison (φ : RingSh.Map f R L)
    (α : A →+* R.Sections) (β : B →+* L.Sections)
    (Q : ModSh R → Prop)
    (P : Cx.MapDevissage σ) : Prop where
  over : φ.LiesOver σ α β
  single {M : ModSh.{0, _, u} R} {N : ModSh.{0, _, v} L}
      (g : ModSh.Map φ M N) (h : Q M) (hg : g.IsBC) (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    P.good (g.arrow.single i).rg

variable [C.Scalar A] [D.Scalar B]
variable {w : (f.pullCx C).Hom D}

open CxSh.Arrow (ofHom)

namespace Comparison

variable {P : Cx.MapDevissage.{u, v} σ}
variable (h : Comparison φ α β Q P)
include h

lemma mono {Q' : ModSh R → Prop} (e : ∀ M, Q' M → Q M) :
    Comparison φ α β Q' P :=
  ⟨h.over, fun g hm => h.single g (e _ hm)⟩

lemma singleAb (hg : MatchPull φ α β Q g) (i : ℤ) :
    P.good ((AbSh.Arrow.ofHom f g).single i).rg :=
  hg.reduce (fun _ _ _ _ g => P.good ((AbSh.Arrow.ofHom f g).single i).rg)
    (fun g hm hbc => h.single g hm hbc i)

lemma semi_terms (hw : ∀ i, MatchPull φ α β Q (w.termMap i)) :
    (ofHom f w).Semilinear σ :=
  (w.semilinear_iff_termMap σ).mpr (fun i => (hw i).semi h.over)

/-- Comparison via terms. -/
lemma terms (b : C.Bounded) (hw : ∀ i, MatchPull φ α β Q (w.termMap i)) :
    P.good (ofHom f w).rg :=
  P.rg_of_terms (h.semi_terms hw) b
    ⟨b.1.imp (fun _ hlo p i e => (hw i).subsingleton p (hlo _ i e)),
     b.2.imp (fun _ hhi p i e => (hw i).subsingleton p (hhi _ i e))⟩
    (fun i => h.singleAb (hw i) i)

/-- Comparison on a stupid truncation. -/
lemma cut (b : C.BoundedAbove) (hw : ∀ i, MatchPull φ α β Q (w.termMap i))
    (n : ℤ) :
    P.good ((ofHom f w).restrict (CxSh.cut.mapsTo _ n)).rg :=
  P.rg_cut (h.semi_terms hw) b
    (b.imp fun _ hi p i e => (hw i).subsingleton p (hi _ i e))
    n (fun i _ => h.singleAb (hw i) i)

end Comparison

/-- Ordinary flat comparison: base change for module cohomologies. -/
structure FlatComparison (σ : A →+* B) (φ : RingSh.Map f R L)
    (α : A →+* R.Sections) (β : B →+* L.Sections)
    (Q : ModSh R → Prop) : Prop where
  flat : σ.Flat
  over : φ.LiesOver σ α β
  module {M : ModSh.{0, _, u} R} {N : ModSh.{0, _, v} L}
      (g : ModSh.Map φ M N) (h : Q M) (hg : g.IsBC) (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    IsBC σ (g.H i)

namespace FlatComparison

variable (h : FlatComparison.{u, v} σ φ α β Q)
include h

lemma comparison : Comparison.{u, v} φ α β Q (Cx.MapDevissage.hbc h.flat) :=
  ⟨h.over, fun {M N} g hm hg i =>
    letI := M.scalar α
    letI := N.scalar β
    AbSh.Arrow.hbc_single (g.semilinear_arrow h.over) (h.module g hm hg) i⟩

lemma terms (b : C.Bounded) (hw : ∀ i, MatchPull φ α β Q (w.termMap i)) :
    (ofHom f w).rg.HBC σ :=
  h.comparison.terms b hw

lemma cut (b : C.BoundedAbove) (hw : ∀ i, MatchPull φ α β Q (w.termMap i))
    (n : ℤ) :
    ((ofHom f w).restrict (CxSh.cut.mapsTo _ n)).rg.HBC σ :=
  h.comparison.cut b hw n

end FlatComparison

end QC

end General

/-! ### Finiteness of projective cohomology -/

open CategoryTheory
open _root_.AlgebraicGeometry (Scheme)
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (spSections)

namespace QC

/-- Finiteness of coherent module cohomology over any Noetherian affine base
for projective schemes. -/
class CohFinite : Prop where
  projective {A : Type} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{0}} (f : X ⟶ Sp A) [IsProjective f] :
    FiniteFor (spSections f) (ModSh.FP (R := 𝒪 X) : ModSh.{0, 0, u} (𝒪 X) → Prop)

end QC

end AbcDConjecture.Transcendence
