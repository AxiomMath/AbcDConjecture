/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Topos.ExactTool
public import AbcDConjecture.Transcendence.Geo.Topos.GodExact
public import AbcDConjecture.Transcendence.Geo.Topos.Rpush
public import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Logic.Function.Basic

/-!
# Exactness of derived pushforward

Ordinary pushforward computes derived pushforward under the stalk criteria here. Derived
pushforward preserves quasi-isomorphisms, low-degree quasi-isomorphisms, lower bounds, and short
exact sequences under the stated hypotheses.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

variable {S : Site} {T : Site}
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}

namespace Geom

open CategoryTheory

variable (f : Geom S T) (A)

lemma pushGermCx (q : T.pt) :
    Site.IsCxGerm (f.pushPre A) (fun U (x : T.ptOver U q) => f.pushCxGerm A x) :=
  fun i => {
    comm := fun j y s => f.pushCxGerm_res A j y i s
    surj := f.pushCxGerm_surj A i
    zero := by
      intro U x s w
      obtain ⟨V,y,j,e,d⟩ := (f.pushCxGerm_eq A x i s 0).mp (w.trans (map_zero _).symm)
      exact ⟨V,y,j,e,d.trans (map_zero _)⟩ }

variable {q : T.pt} {U V : T.Obj}

end Geom

namespace CxSh

namespace Hom

variable (u : A.Hom B) (v : B.Hom C) (f : Geom S T)

def prePush : Cx.NatX (f.pushPre A) (f.pushPre B) where
  app _ := u.onSection _
  naturality _ := rfl

lemma pushGerm_maps (q : T.pt) :
    (f.pushGermCx A q).Maps (f.pushGermCx B q) (u.prePush f) ((u.push f).app q) :=
  fun _ _ => rfl

lemma test_push_of_often (t : ExactTest) (q : T.pt) (i)
    (h : Site.OftenChart q fun U =>
      t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i)) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  ((u.pushGerm_maps f q).term i).test ((v.pushGerm_maps f q).term i) t h

lemma test_push (t : ExactTest) (i)
    (h : ∀ U, t.Holds ((u.onSection (f.overSh U)).f i) ((v.onSection (f.overSh U)).f i))
    (q : T.pt) :
    t.Holds (((u.push f).app q).f i) (((v.push f).app q).f i) :=
  u.test_push_of_often v f t q i (Site.oftenChart_of_forall q h)

variable {u v} {f}

end Hom

variable {b : ℤ}

lemma IsGE.pushCx (h : A.IsGE b) (f : Geom S T) :
    (f.pushCx A).IsGE b :=
  fun q i hi => (Hom.id A).test_push (.id _) f .trivial i
    (fun U => h.sectionCx (f.overSh U) i hi) q

lemma BoundedBelow.pushCx (h : A.BoundedBelow) (f : Geom S T) :
    (f.pushCx A).BoundedBelow :=
  h.imp fun _ h => h.pushCx f

lemma BoundedBelow.Rpush (h : A.BoundedBelow) (f : Geom S T) :
    (f.Rpush A).BoundedBelow :=
  h.god.pushCx f

namespace Arrow

variable {B : CxSh T} {R : Site} {C : CxSh R}

def QisoLE (u : A.Arrow B) (b : ℤ) : Prop :=
  ∀ p, (u.app p).QisoLE b

variable {u : A.Arrow B} {v : B.Arrow C}

lemma QisoLE.mono (hu : u.QisoLE b) {a} (e : a ≤ b) : u.QisoLE a :=
  fun p => (hu p).mono e

lemma QisoLE.comp (hv : v.QisoLE b) (hu : u.QisoLE b) : (v.comp u).QisoLE b :=
  fun p => (hv p).comp (hu _)

end Arrow

lemma Hom.QisoLE.arrow {u : A.Hom B} (hu : u.QisoLE b) : u.arrow.QisoLE b := hu

end CxSh
end AbcDConjecture.Transcendence
