/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.PushCx
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Logic.Function.Basic

/-!
# Derived direct image

`f.Rpush A` is direct image of the Godement complex.
* `u.Rpush` has the same signature as ordinary `u.push`, in particular
  for arrows it is a **base-change arrow**, functorial in commuting
  squares.
* `f.leray A` goes from global cochains of A to global cochains
  of `f.Rpush A`.
* `Geom.composeR f g A` goes from the composite Rpush to iterated Rpush.

Functoriality and chain maps for derived direct image. In the bounded-below case, the
quasi-isomorphism results use acyclicity.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]

namespace CxSh

namespace Hom
variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable {f : A.Hom B} {g : B.Hom C}

lemma Qiso.comp (hg : g.Qiso) (hf : f.Qiso) : (g.comp f).Qiso :=
  fun p => (hg p).comp (hf p)

end Hom

namespace Arrow
variable {A : CxSh S} {B : CxSh T} {C : CxSh R}
variable {u : A.Arrow B} {v : B.Arrow C}

/-- Stalkwise quasi-isomorphism (pullback to target site's side). -/
def Qiso (u : A.Arrow B) : Prop :=
  ∀ p, (u.app p).Qiso

lemma Qiso.comp (hv : v.Qiso) (hu : u.Qiso) : (v.comp u).Qiso :=
  fun p => (hv p).comp (hu _)

end Arrow

lemma Hom.Qiso.arrow {A : CxSh S} {B : CxSh S} {f : A.Hom B} (hf : f.Qiso) :
    f.arrow.Qiso := hf

end CxSh

namespace Geom
variable (f : Geom S T) (A : CxSh S)

abbrev Rpush : CxSh T := f.pushCx A.god

abbrev Rcounit : (f.Rpush A).Arrow A.god := f.counitCx A.god

abbrev pushToR : (f.pushCx A).Hom (f.Rpush A) :=
  A.augment.push f

lemma Rcounit_pushToR :
    (f.Rcounit A).comp (f.pushToR A).arrow =
      A.augment.arrow.comp (f.counitCx A) :=
  A.augment.counit_push f

end Geom

namespace CxSh

namespace Arrow

variable {S' : Site} {S'' : Site} {T' : Site} {T'' : Site}
variable {A : CxSh S} {B : CxSh S'} {C : CxSh S''}

/-- Derived direct image over a square (base change). -/
@[implicit_reducible]
def Rpush (u : A.Arrow B) (f : Geom S T) (g : Geom S' T') (i : Geom T' T)
    (h : i.comp g = f.comp u.base) :
    (f.Rpush A).Arrow (g.Rpush B) :=
  u.god.push f g i h

variable {f : Geom S T} {g : Geom S' T'} {k : Geom S'' T''}
variable {i : Geom T' T} {j : Geom T'' T'}

@[simp] lemma Rpush_id (h) : (id A).Rpush f f (.id _) h = id _ :=
  (push_congr god_id rfl h h).trans (push_id (A := A.god) h)

end Arrow

namespace Hom

variable {A : CxSh S} {B : CxSh S} {C : CxSh S}
variable (f : Geom S T)

def Rpush (u : A.Hom B) (f : Geom S T) : (f.Rpush A).Hom (f.Rpush B) :=
  u.god.push f

@[simp] lemma Rpush_id : (id A).Rpush f = id _ := by
  rw [Rpush, god_id, push_id]

@[simp] lemma Rpush_zero : (0 : A.Hom B).Rpush f = 0 := by
  rw [Rpush, god_zero, push_zero]

end Hom

end CxSh

namespace Geom

variable (f : Geom S T) (A : CxSh S)

/-! ### Global sections -/

def globalToPush :
    A.globalCx ⟶ₖ (f.pushCx A).globalCx :=
  (f.pushGlobalCx A).inverse (f.pushGlobalCx_bijective A)

@[simp] lemma pushGlobal_toPush :
    (f.pushGlobalCx A).comp (f.globalToPush A) = .id _ :=
  Cx.Hom.ext fun _ => Cx.Hom.f_inverse_apply (f.pushGlobalCx A) (f.pushGlobalCx_bijective A)

@[simp] lemma globalToPush_push :
    (f.globalToPush A).comp (f.pushGlobalCx A) = .id _ :=
  Cx.Hom.ext fun _ => Cx.Hom.inverse_f_apply (f.pushGlobalCx A) (f.pushGlobalCx_bijective A)

end Geom

namespace Geom

variable (f : Geom S T) (g : Geom T R)

/-! ### Ordinary adjunction and composition -/

def adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.pushCx A) :=
  (f.intoPush (.id _) u (h.trans (Geom.id_comp f).symm)).vertical rfl

lemma counit_adjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.counitCx A).comp (f.adjoint u h).arrow = u := by
  rw [adjoint, CxSh.Arrow.arrow_vertical, counit_intoPush]

variable (A : CxSh S)

/-- First counit over g. -/
@[implicit_reducible]
def mid :
    ((g.comp f).pushCx A).Arrow (f.pushCx A) :=
  f.intoPush g ((g.comp f).counitCx A) rfl

lemma counit_mid :
    (f.counitCx A).comp (f.mid g A) = (g.comp f).counitCx A :=
  f.counit_intoPush ..

end Geom

namespace CxSh.Arrow

variable {S' : Site} {T' : Site} {R' : Site}
variable {f : Geom S T} {f' : Geom S' T'}
variable {g : Geom T R} {g' : Geom T' R'}
variable {i : Geom T' T} {j : Geom R' R}
variable {A : CxSh S} {B : CxSh S'}

lemma paste (u : A.Arrow B)
    (hu : i.comp f' = f.comp u.base) (hl : j.comp g' = g.comp i) :
    j.comp (g'.comp f') = (g.comp f).comp u.base := by
  rw [← Geom.comp_assoc, hl, Geom.comp_assoc, hu, Geom.comp_assoc]

lemma mid (u : A.Arrow B)
    (hu : i.comp f' = f.comp u.base) (hl : j.comp g' = g.comp i) :
    (f'.mid g' B).comp (u.push _ _ _ (u.paste hu hl)) =
      (u.push f f' i hu).comp (f.mid g A) := by
  refine f'.intoPush_ext hl ?_
  rw [← comp_assoc, Geom.counit_mid, counit_push, ← comp_assoc,
      counit_push, comp_assoc, Geom.counit_mid]

end CxSh.Arrow

namespace Geom

variable (f : Geom S T)

/-- A representative of the derived adjoint of an actual arrow. -/
def Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) : B.Hom (f.Rpush A) :=
  (f.pushToR A).comp (f.adjoint u h)

lemma Rcounit_Radjoint {B : CxSh T} {A : CxSh S}
    (u : B.Arrow A) (h : u.base = f) :
    (f.Rcounit A).comp (f.Radjoint u h).arrow = A.augment.arrow.comp u := by
  rw [Radjoint, CxSh.Hom.comp_arrow, ← CxSh.Arrow.comp_assoc, Rcounit_pushToR,
      CxSh.Arrow.comp_assoc, counit_adjoint]

variable (g : Geom T R) (A : CxSh S)

end Geom
end AbcDConjecture.Transcendence
