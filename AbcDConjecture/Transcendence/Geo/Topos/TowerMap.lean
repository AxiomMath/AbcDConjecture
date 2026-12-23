/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Shift
public import AbcDConjecture.Transcendence.Geo.Cx.Tower
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Tower
public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.InjSurj

/-!
# Maps on product totalization

`CxSh.Tower.Arrow`: map of towers over a change of site.
`CxSh.Tower.Hom`: ordinary map of towers.
Both have functorial `tot`, compatible with stalk/section towers,
and with the projection π to column 0 and the augmentation aug.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.CxSh

lemma Arrow.congr_heq_app {S : Site} {R : Site} {A : CxSh S} {B : CxSh R}
    {f g : A.Arrow B} (h : f = g) (p : R.pt) : HEq (f.app p) (g.app p) := by rw [h]

namespace Hom

variable {S : Site} {A : CxSh S} {B : CxSh S} {C : CxSh S}

@[simp] lemma comp_zero (g : B.Hom C) : g.comp (0 : A.Hom B) = 0 :=
  ext fun p => Cx.Hom.ext fun i _ => map_zero ((g.app p).f i)

@[simp] lemma zero_comp (f : A.Hom B) : (0 : B.Hom C).comp f = 0 := rfl

lemma comp_add (g : B.Hom C) (f f' : A.Hom B) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext fun p => Cx.Hom.ext fun i _ => map_add ((g.app p).f i) _ _

lemma add_comp (g g' : B.Hom C) (f : A.Hom B) :
    (g + g').comp f = g.comp f + g'.comp f := rfl

def compAdd : B.Hom C →+ A.Hom B →+ A.Hom C where
  toFun g := ⟨⟨g.comp, comp_zero g⟩, comp_add g⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def appAdd (p : S.pt) : A.Hom B →+ (A.stalk p ⟶ₖ B.stalk p) where
  toFun f := f.app p
  map_zero' := rfl
  map_add' _ _ := rfl

def onSectionAdd (U : Sh S) : A.Hom B →+ (A.sectionCx U ⟶ₖ B.sectionCx U) where
  toFun f := f.onSection U
  map_zero' := rfl
  map_add' _ _ := rfl

end Hom
namespace Tower

variable {S : Site} {R : Site} {Q : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable {X : ℕ → CxSh S} {T : Tower X}

section
variable {Y : ℕ → CxSh R} {Z : ℕ → CxSh Q} {U : Tower Y} {V : Tower Z}

structure Arrow (T : Tower X) (U : Tower Y) where
  base : Geom R S
  stalk (p : R.pt) : (T.stalk (base p)).Hom (U.stalk p)
  map (n : ℕ) (i : ℤ) :
    (base.pullSheets ((X n).sheets i)).Map ((Y n).sheets i)
      (fun p => ((stalk p).app n).f i)

namespace Arrow

@[implicit_reducible]
def app (f : Arrow T U) (n : ℕ) : (X n).Arrow (Y n) where
  base := f.base
  app p := (f.stalk p).app n
  map := f.map n

lemma ext {f g : Arrow T U} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨b,f,hf⟩
  rcases g with ⟨b',g,hg⟩
  obtain rfl : b = b' := congrArg CxSh.Arrow.base (h 0)
  obtain rfl : f = g := funext fun p => Cx.Tower.Hom.ext fun n =>
    eq_of_heq (CxSh.Arrow.congr_heq_app (h n) p)
  rfl

@[implicit_reducible]
def id (T : Tower X) : Arrow T T where
  base := .id _
  stalk _ := .id _
  map n := (CxSh.Arrow.id (X n)).map

@[implicit_reducible]
def comp (g : Arrow U V) (f : Arrow T U) : Arrow T V where
  base := f.base.comp g.base
  stalk p := (g.stalk p).comp (f.stalk _)
  map n := ((g.app n).comp (f.app n)).map

@[implicit_reducible]
def tot (f : Arrow T U) : T.tot.Arrow U.tot :=
  .ofHom f.base (U.liftHom
    (fun p => (f.stalk p).tot.comp (T.proj (f.base p)))
    (fun i n => (f.map n _).comp (f.base.pull_map (T.component i n).map)))

lemma proj_tot (f : Arrow T U) (p : R.pt) :
    (U.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (T.proj (f.base p)) :=
  U.proj_liftHom ..

lemma tot_id : (id T).tot = .id _ :=
  T.arrow_ext rfl fun p => heq_of_eq ((id T).proj_tot p)

lemma tot_comp (g : Arrow U V) (f : Arrow T U) :
    (g.comp f).tot = g.tot.comp f.tot := by
  refine V.arrow_ext rfl fun p => heq_of_eq ?_
  erw [CxSh.Arrow.comp_app, ← Cx.Hom.comp_assoc, proj_tot, proj_tot,
    Cx.Hom.comp_assoc, proj_tot]
  rfl

lemma semilinear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar L] [U.IsLinear L] {σ : K →+* L}
    (f : Arrow T U) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  U.semilinear_arrow_of_proj fun p => by
    rw [proj_tot]
    have hp : (f.stalk p).Semilinear σ := fun n => h n p
    exact hp.tot.comp (T.linear_proj _).semi

end Arrow
end

section
variable {Y : ℕ → CxSh S} {Z : ℕ → CxSh S} {U : Tower Y} {V : Tower Z}

structure Hom (T : Tower X) (U : Tower Y) where
  app (n : ℕ) : (X n).Hom (Y n)
  comm (n : ℕ) : (U.d n).comp (app n) = (app (n+1)).comp (T.d n)

namespace Hom

lemma ext {f g : Hom T U} (h : ∀ n, f.app n = g.app n) : f = g := by
  rcases f with ⟨f,hf⟩
  rcases g with ⟨g,hg⟩
  obtain rfl : f = g := funext h
  rfl

def stalk (f : Hom T U) (p : S.pt) : (T.stalk p).Hom (U.stalk p) where
  app n := (f.app n).app p
  comm n := congrArg (fun g => g.app p) (f.comm n)

@[implicit_reducible]
def arrow (f : Hom T U) : Arrow T U where
  base := .id _
  stalk := f.stalk
  map n := (f.app n).arrow.map

def tot (f : Hom T U) : T.tot.Hom U.tot :=
  f.arrow.tot.vertical rfl

lemma arrow_tot (f : Hom T U) : f.tot.arrow = f.arrow.tot := rfl

lemma proj_tot (f : Hom T U) (p : S.pt) :
    (U.proj p).comp (f.tot.app p) = (f.stalk p).tot.comp (T.proj p) :=
  f.arrow.proj_tot p

lemma proj_tot_f (f : Hom T U) (p : S.pt) (i x) :
    (U.proj p).f i ((f.tot.app p).f i x) =
      (f.stalk p).tot.f i ((T.proj p).f i x) :=
  Cx.Hom.congr_f (f.proj_tot p) x

def id (T : Tower X) : Hom T T where
  app _ := .id _
  comm _ := rfl

def comp (g : Hom U V) (f : Hom T U) : Hom T V where
  app n := (g.app n).comp (f.app n)
  comm n := by
    rw [← CxSh.Hom.comp_assoc, g.comm, CxSh.Hom.comp_assoc, f.comm]
    rfl

lemma arrow_comp (g : Hom U V) (f : Hom T U) :
    (g.comp f).arrow = g.arrow.comp f.arrow :=
  Arrow.ext fun _ => CxSh.Hom.comp_arrow _ _

lemma tot_id : (id T).tot = .id _ :=
  CxSh.Hom.arrow_injective Arrow.tot_id

lemma tot_comp (g : Hom U V) (f : Hom T U) :
    (g.comp f).tot = g.tot.comp f.tot := by
  apply CxSh.Hom.arrow_injective
  rw [arrow_tot, arrow_comp, Arrow.tot_comp, CxSh.Hom.comp_arrow]
  rfl

instance : Zero (Hom T U) where
  zero := ⟨fun _ => 0, by simp⟩

instance : Add (Hom T U) where
  add f g := ⟨fun i => f.app i + g.app i, fun i =>
    (map_add (CxSh.Hom.compAdd (A := X i) (U.d i)) _ _).trans (by
      change ((U.d i).comp (f.app i)) + ((U.d i).comp (g.app i)) = _
      rw [f.comm, g.comm]
      rfl)⟩

instance : Neg (Hom T U) where
  neg f := ⟨fun i => -f.app i, fun i =>
    (map_neg (CxSh.Hom.compAdd (A := X i) (U.d i)) _).trans (by
      change -((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

instance : Sub (Hom T U) where
  sub f g := ⟨fun i => f.app i - g.app i, fun i =>
    (map_sub (CxSh.Hom.compAdd (A := X i) (U.d i)) _ _).trans (by
      change ((U.d i).comp (f.app i)) - ((U.d i).comp (g.app i)) = _
      rw [f.comm, g.comm]
      rfl)⟩

instance : SMul ℕ (Hom T U) where
  smul z f := ⟨fun i => z • f.app i, fun i =>
    (map_nsmul (CxSh.Hom.compAdd (A := X i) (U.d i)) z _).trans (by
      change z • ((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

instance : SMul ℤ (Hom T U) where
  smul z f := ⟨fun i => z • f.app i, fun i =>
    (map_zsmul (CxSh.Hom.compAdd (A := X i) (U.d i)) z _).trans (by
      change z • ((U.d i).comp (f.app i)) = _
      rw [f.comm]
      rfl)⟩

lemma app_injective : Function.Injective (app : Hom T U → _) :=
  fun _ _ h => ext (congrFun h)

instance : AddCommGroup (Hom T U) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

lemma tot_zero : (0 : Hom T U).tot = 0 := by
  refine U.hom_ext_apply fun p i x => ?_
  rw [proj_tot_f]
  exact (map_zero ((U.proj p).f i)).symm

lemma tot_add (f g : Hom T U) : (f + g).tot = f.tot + g.tot := by
  refine U.hom_ext_apply fun p i x => ?_
  rw [proj_tot_f]
  change _ = (U.proj p).f i ((f.tot.app p).f i x + (g.tot.app p).f i x)
  rw [map_add, proj_tot_f, proj_tot_f]
  rfl

lemma semilinear_tot [∀ n, (X n).Scalar K] [T.IsLinear K]
    [∀ n, (Y n).Scalar L] [U.IsLinear L] {σ : K →+* L}
    (f : Hom T U) (h : ∀ n, (f.app n).Semilinear σ) :
    f.tot.Semilinear σ :=
  f.arrow.semilinear_tot h

end Hom
end

end Tower

lemma map_reindex {S : Site} (A : CxSh S) {i j : ℤ} (h : i = j) :
    (A.sheets i).Map (A.sheets j) (fun p => (A.stalk p).reindex h) := by
  subst j
  exact .id _

namespace Tower

variable {S : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable {X : ℕ → CxSh S} {Y : ℕ → CxSh R} (T : Tower X) {U : Tower Y}
open Cx.Tower (vdeg)
open scoped Cx.Tower

/-! ### Projection and augmentation -/

def π : T.tot.Hom (X 0) where
  app p := (T.stalk p).π.comp (T.proj p)
  map i := ((X 0).map_reindex (show vdeg i 0 = i by vomega)).comp (T.component i 0).map

section
variable {A : CxSh S}
variable (a : A.Hom (X 0)) (w : (T.d 0).comp a = 0)

include w in
lemma stalk_aug_cond (p : S.pt) :
    ((T.stalk p).d 0).comp (a.app p) = 0 :=
  congrArg (fun f => f.app p) w

def aug : A.Hom T.tot :=
  T.liftHom (fun p => (T.stalk p).aug (a.app p) (T.stalk_aug_cond a w p))
    (by
      intro i n
      by_cases hn : n = 0
      · subst n
        simp only [Cx.Tower.aug_f_apply, Cx.Tower.eval_entry]
        exact ((X 0).map_reindex _).comp (a.map i)
      · simp only [Cx.Tower.aug_f_apply, Cx.Tower.eval_entry_ne hn]
        exact fun _ _ _ => Sheets.good_zero _ _)

lemma proj_aug (p : S.pt) :
    (T.proj p).comp ((T.aug a w).app p) =
      (T.stalk p).aug (a.app p) (T.stalk_aug_cond a w p) :=
  T.proj_liftHom ..

lemma Arrow.map_aug {B : CxSh R} (b : B.Hom (Y 0)) (w' : (U.d 0).comp b = 0)
    (f : Arrow T U) (g : A.Arrow B)
    (h : b.arrow.comp g = (f.app 0).comp a.arrow) :
    (U.aug b w').arrow.comp g = f.tot.comp (T.aug a w).arrow := by
  rcases g with ⟨c,g,hg⟩
  have e := congrArg CxSh.Arrow.base h
  change c.comp (.id _) = (Geom.id _).comp f.base at e
  rw [Geom.comp_id, Geom.id_comp] at e
  subst c
  refine U.arrow_ext ((Geom.comp_id f.base).trans (Geom.id_comp f.base).symm) fun p => heq_of_eq ?_
  change (U.proj p).comp (((U.aug b w').app p).comp (g p)) =
    (U.proj p).comp ((f.tot.app p).comp ((T.aug a w).app (f.base p)))
  erw [← Cx.Hom.comp_assoc, proj_aug, ← Cx.Hom.comp_assoc,
    f.proj_tot, Cx.Hom.comp_assoc, proj_aug]
  have ep : (b.app p).comp (g p) =
      ((f.stalk p).app 0).comp (a.app (f.base p)) :=
    eq_of_heq (CxSh.Arrow.congr_heq_app h p)
  exact Cx.Tower.map_aug _ _ _ _ _ _ ep

end
end Tower
end AbcDConjecture.Transcendence.CxSh
