/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Actions
public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.AbArrow
public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.AbSingle
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Geom
public import AbcDConjecture.Transcendence.Geo.Topos.Linear
public import AbcDConjecture.Transcendence.Geo.Topos.Quotient
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.AbQuot
public import AbcDConjecture.Transcendence.Geo.Topos.AbStep

/-!
# The cohomology sheaves of a complex

`X.cycles i`, `X.H i`, `X.cyclesCl i`; `f.H i` on arrows.
`X.toH U i`: ordinary section-complex cohomology →
sections of the cohomology sheaf.
All defined by the corresponding stalk maps.
-/

@[expose] public section

noncomputable section

open Function

namespace AbcDConjecture.Transcendence.CxSh

variable {S : Site} {T : Site} {T' : Site}
variable {X : CxSh S} {X' : CxSh S} {X'' : CxSh S}
variable {Y : CxSh T} {Z : CxSh T'}
variable {i : ℤ}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}

section

variable (X i)

lemma cycles_open : (X.term i).IsOpenSub (fun p => (X.stalk p).cycles i) :=
  (X.d rfl).kernel_open

lemma boundaries_open : (X.term i).IsOpenSub (fun p => (X.stalk p).boundaries i) :=
  (X.d (sub_add_cancel i 1)).range_open

@[implicit_reducible]
def cycles : AbSh S :=
  (X.term i).sub _ (X.cycles_open i)

def cyclesVal : (X.cycles i).Hom (X.term i) :=
  (X.term i).subtype _ (X.cycles_open i)

lemma cycle_cyclesVal (p : S.pt) (x) :
    (X.stalk p).Cycle ((X.cyclesVal i).app p x) := x.2

lemma cyclesCl_open :
    (X.cycles i).sheets.KernelPairOpen (fun p => (X.stalk p).cyclesCl i) := by
  intro U s t hs ht p x e
  simp only [Cx.cyclesCl_apply] at e
  obtain ⟨V,y,j,rfl,h⟩ := X.boundaries_open i
    (((X.cyclesVal i).map hs).sub ((X.cyclesVal i).map ht)) x
    ((Cx.cl_eq_cl (X.cycle_cyclesVal i _ _) (X.cycle_cyclesVal i _ _)).mp e)
  refine ⟨V,y,j,rfl,fun q z => ?_⟩
  simp only [Cx.cyclesCl_apply]
  exact (Cx.cl_eq_cl (X.cycle_cyclesVal i _ _) (X.cycle_cyclesVal i _ _)).mpr (h q z)

lemma _root_.AbcDConjecture.Transcendence.Cx.cyclesCl_surjective (W : Cx) (n : ℤ) :
    Surjective (W.cyclesCl n) := by
  intro a
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj a
  exact ⟨⟨x,hx⟩, (Cx.cl_def hx).symm⟩

/-- Cohomology sheaf. -/
@[implicit_reducible]
def H : AbSh S where
  stalk p := (X.stalk p).H i
  sheets := (X.cycles i).sheets.quotient _ (X.cyclesCl_open i)
    (fun p => (X.stalk p).cyclesCl_surjective i)
  additive := Sheets.Map.additive_of_surjective
    (fun p => (X.stalk p).cyclesCl i)
    (Sheets.map_quotient ..)
    (fun p => (X.stalk p).cyclesCl_surjective i)

def cyclesCl : (X.cycles i).Hom (X.H i) :=
  ⟨fun p => (X.stalk p).cyclesCl i, Sheets.map_quotient ..⟩

lemma cyclesCl_apply (p : S.pt) (x) :
    (X.cyclesCl i).app p x = (X.stalk p).cl ((X.cyclesVal i).app p x) :=
  Cx.cyclesCl_apply _

lemma cyclesCl_surjective (p : S.pt) : Surjective ((X.cyclesCl i).app p) :=
  (X.stalk p).cyclesCl_surjective i

lemma good_cl {U : S.Obj} {s : S.Fam (fun p => (X.stalk p).E i) U}
    (hs : (X.sheets i).Good s)
    (hc : ∀ p x, (X.stalk p).Cycle (s p x)) :
    (X.H i).sheets.Good (fun p x => (X.stalk p).cl (s p x)) := by
  have : (X.cycles i).sheets.Good (fun p x => ⟨s p x, hc p x⟩) := hs
  exact ((X.cyclesCl i).map this).congr (fun p x => X.cyclesCl_apply i p _)

end

namespace Arrow

@[implicit_reducible]
def cycles (f : X.Arrow Y) (i : ℤ) : (X.cycles i).Arrow (Y.cycles i) :=
  (f.term i).restrict (X.cycles_open i) (Y.cycles_open i)
    (fun p _ hx => Cx.Cycle.map hx (f.app p))

lemma H_cyclesCl (f : X.Arrow Y) (i : ℤ) (p : T.pt) (x) :
    (f.app p).H i ((X.cyclesCl i).app _ x) =
      (Y.cyclesCl i).app p ((f.cycles i).app p x) := by
  rw [cyclesCl_apply, cyclesCl_apply, Cx.Hom.H_cl _ (X.cycle_cyclesVal i _ x)]
  rfl

@[implicit_reducible]
def H (f : X.Arrow Y) (i : ℤ) : (X.H i).Arrow (Y.H i) where
  base := f.base
  app p := (f.app p).H i
  map := (f.base.pull_map (X.cyclesCl i).map).of_surjective
    (fun p => X.cyclesCl_surjective i (f.base p))
    (fun _ _ hs => ((Y.cyclesCl i).map ((f.cycles i).map hs)).congr
      (fun p _ => (f.H_cyclesCl i p _).symm))

@[simp] lemma id_H (i : ℤ) : (id X).H i = .id _ :=
  AbSh.Arrow.ext rfl fun _ => heq_of_eq (Cx.Hom.id_H i)

end Arrow

namespace Hom

def cycles (f : X.Hom X') (i : ℤ) : (X.cycles i).Hom (X'.cycles i) :=
  (f.term i).restrict (X.cycles_open i) (X'.cycles_open i)
    (fun p _ hx => Cx.Cycle.map hx (f.app p))

def H (f : X.Hom X') (i : ℤ) : (X.H i).Hom (X'.H i) where
  app p := (f.app p).H i
  map := by
    rw [← Geom.pull_id (X.H i).sheets]
    exact (f.arrow.H i).map

@[simp] lemma id_H (i : ℤ) : (id X).H i = .id _ :=
  AbSh.Hom.ext (funext fun _ => Cx.Hom.id_H i)

@[simp] lemma zero_H (i : ℤ) : (0 : X.Hom X').H i = 0 :=
  AbSh.Hom.ext (funext fun _ => Cx.Hom.zero_H i)

@[simp] lemma add_H (f g : X.Hom X') (i : ℤ) :
    (f+g).H i = f.H i + g.H i :=
  AbSh.Hom.ext (funext fun p => Cx.Hom.add_H (f.app p) (g.app p) i)

end Hom

section

variable [X.Scalar K]

@[implicit_reducible]
def cyclesSubmodule (W : Cx) [W.Scalar K] (i : ℤ) : Submodule K (W.E i) where
  __ := W.cycles i
  smul_mem' r _ hx := Cx.Cycle.smul r hx

instance scalarCycles : (X.cycles i).Scalar K where
  inst p := (inferInstance : Module K (cyclesSubmodule (K := K) (X.stalk p) i))
  map r := ((X.smulMap r).cycles i).map

instance scalarH : (X.H i).Scalar K where
  inst p := (inferInstance : Module K ((X.stalk p).H i))
  map r := ((X.smulMap r).H i).map

lemma Arrow.Semilinear.H [Y.Scalar L] {f : X.Arrow Y} (hf : f.Semilinear σ) (i : ℤ) :
    (f.H i).Semilinear σ :=
  fun p => (hf p).H_smul

lemma Hom.Semilinear.H [X'.Scalar L] {f : X.Hom X'} (hf : f.Semilinear σ) (i : ℤ) :
    (f.H i).Semilinear σ := hf.arrow.H i

lemma Arrow.Linear.H [Y.Scalar K] {f : X.Arrow Y} (hf : f.Linear K) (i : ℤ) :
    (f.H i).Linear K := hf.semi.H i

lemma Hom.Linear.H [X'.Scalar K] {f : X.Hom X'} (hf : f.Linear K) (i : ℤ) :
    (f.H i).Linear K := hf.semi.H i

end

variable {U : Sh S} {U' : Sh S} {V : Sh T}

end AbcDConjecture.Transcendence.CxSh
