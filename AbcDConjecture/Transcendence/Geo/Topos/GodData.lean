/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Tower
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose

/-!
# Product data for a Godement cochain

`A.dataEval U p x i` extracts data from degree `i` cochains on `U` at
one point `p, x`. `A.dataEval_bijective` says they are freely assignable.
This presentation is natural with respect to all arrows and pieces.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.CxSh

open Cx.Tower (vdeg)
open scoped Cx.Tower

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable (A : CxSh S)

/-- Product of entries at one point: entry 0 in the stalk of A,
entry n+1 in the stalk of step n. -/
@[implicit_reducible]
def godData (i : ℤ) (p : S.pt) : AddCommGrpCat :=
  AddCommGrpCat.of ((A.stalk p).E i ×
    (∀ n : ℕ, ((A.step n).stalk p).E (vdeg i (n+1))))

variable {A} {p : S.pt} {i : ℤ}

def dataHead : A.godData i p →+ (A.stalk p).E i :=
  AddMonoidHom.fst _ _

def dataTail (n : ℕ) :
    A.godData i p →+ ((A.step n).stalk p).E (vdeg i (n+1)) :=
  (Pi.evalAddMonoidHom _ n).comp (AddMonoidHom.snd _ _)

def mkData (A : CxSh S) (x : (A.stalk p).E i)
    (y : ∀ n, ((A.step n).stalk p).E (vdeg i (n + 1))) :
    A.godData i p := (x, y)

@[simp] lemma dataHead_mkData (x : (A.stalk p).E i) (y) :
    dataHead (A.mkData x y) = x := rfl

@[simp] lemma dataTail_mkData (x : (A.stalk p).E i) (y) (n) :
    dataTail n (A.mkData x y) = y n := rfl

lemma data_ext {z w : A.godData i p} (h : dataHead z = dataHead w)
    (k : ∀ n, dataTail n z = dataTail n w) : z = w :=
  Prod.ext h (funext k)

def mkDataAdd (A : CxSh S) {D : Type*} [AddCommGroup D]
    (x : D →+ (A.stalk p).E i)
    (y : ∀ n, D →+ ((A.step n).stalk p).E (vdeg i (n + 1))) :
    D →+ A.godData i p :=
  x.prod (AddMonoidHom.pi y)

instance (priority := low) [A.Scalar K] : Module K (A.godData i p) :=
  (inferInstance : Module K ((A.stalk p).E i ×
    (∀ n : ℕ, ((A.step n).stalk p).E (vdeg i (n+1)))))

@[simp] lemma dataHead_scalar [A.Scalar K] (r : K) (z : A.godData i p) :
    dataHead (r • z) = r • dataHead z := rfl

@[simp] lemma dataTail_scalar [A.Scalar K] (n) (r : K) (z : A.godData i p) :
    dataTail n (r • z) = r • dataTail n z := rfl

section
variable (A)

/-- Extract at a positive step. -/
def extractNext (n : ℕ) (p : S.pt) :
    (A.step (n+1)).stalk p ⟶ₖ (A.step n).stalk p :=
  extract (A.step n).stalk p

def extractEvalNext (n : ℕ) (U : Sh S) (p : S.pt) (x : U p) :
    (A.step (n+1)).sectionCx U ⟶ₖ (A.step n).stalk p :=
  (A.extractNext n p).comp ((A.step (n+1)).sectionEval U p x)

lemma extractEvalNext_bijective (n : ℕ) (U : Sh S) (i : ℤ) :
    Function.Bijective (fun s p x => (A.extractEvalNext n U p x).f i s) :=
  extractEval_bijective (A.step n).stalk U i

def dataOfTot (p : S.pt) (i : ℤ) :
    (A.cosimp.stalk p).tot.E i →+ A.godData i p :=
  A.mkDataAdd
    (((A.stalk p).reindex (by vomega)).comp
      (((extract A.stalk p).f _).comp (Cx.Tower.eval 0)))
    (fun n => ((A.extractNext n p).f _).comp (Cx.Tower.eval (n+1)))

lemma dataHead_ofTot (z : (A.cosimp.stalk p).tot.E i) :
    dataHead (A.dataOfTot p i z) =
      (A.stalk p).reindex (by vomega) ((extract _ p).f _ (Cx.Tower.eval 0 z)) := rfl

lemma dataTail_ofTot (n : ℕ) (z : (A.cosimp.stalk p).tot.E i) :
    dataTail n (A.dataOfTot p i z) =
      (A.extractNext n p).f _ (Cx.Tower.eval (n+1) z) := rfl

def dataExtract (p : S.pt) (i : ℤ) : (A.god.stalk p).E i →+ A.godData i p :=
  (A.dataOfTot p i).comp ((A.godProj p).f i)

def dataEval (U : Sh S) (p : S.pt) (x : U p) (i : ℤ) :
    (A.cochains U).E i →+ A.godData i p :=
  (A.dataExtract p i).comp ((A.god.sectionEval U p x).f i)

variable {U : Sh S}

lemma dataHead_eval (x : U p) (s : (A.cochains U).E i) :
    dataHead (A.dataEval U p x i s) =
      (A.stalk p).reindex (by vomega) ((extractEval A.stalk U p x).f _
        (Cx.Tower.eval 0 ((A.cochainUnpack U).f i s))) := rfl

lemma dataTail_eval (n : ℕ) (x : U p) (s : (A.cochains U).E i) :
    dataTail n (A.dataEval U p x i s) =
      (A.extractEvalNext n U p x).f _ (Cx.Tower.eval (n+1) ((A.cochainUnpack U).f i s)) :=
  rfl

lemma dataEval_ext {s t : (A.cochains U).E i}
    (h : ∀ p x, A.dataEval U p x i s = A.dataEval U p x i t) :
    s = t := by
  refine (A.cochainUnpack_bijective U i).1 (Cx.Tower.tot_ext ?_)
  rintro (_ | n)
  · refine extractEval_ext A.stalk (U := U) (fun p x => ?_)
    have e := congrArg dataHead (h p x)
    rw [dataHead_eval, dataHead_eval] at e
    exact (Cx.bijective_reindex _).1 e
  · refine (A.extractEvalNext_bijective n U _).1 (funext fun p => funext fun x => ?_)
    have e := congrArg (dataTail n) (h p x)
    rw [dataTail_eval, dataTail_eval] at e
    exact e

lemma dataEval_bijective (U : Sh S) (i : ℤ) :
    Function.Bijective (fun s p x => A.dataEval U p x i s) := by
  refine ⟨fun _ _ e => A.dataEval_ext (fun p x => congrFun (congrFun e p) x), ?_⟩
  intro z
  obtain ⟨a,ha⟩ := (extractEval_bijective A.stalk U (vdeg i 0)).2
    (fun p x => (A.stalk p).reindex (by vomega) (dataHead (z p x)))
  choose b hb using fun n =>
    (A.extractEvalNext_bijective n U _).2 (fun p x => dataTail n (z p x))
  let t : (A.cosimp.sec U).tot.E i :=
    Cx.Tower.pack _ (fun n => match n with | 0 => a | n+1 => b n)
  refine ⟨(A.cochainPack U).f i t, funext fun p => funext fun x => ?_⟩
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_eval, cochainUnpack_pack]
    have e := congrFun (congrFun ha p) x
    dsimp only at e
    change (A.stalk p).reindex _ ((extractEval A.stalk U p x).f _ a) = _
    rw [e, Cx.reindex_reindex, Cx.reindex_refl]
  · rw [dataTail_eval, cochainUnpack_pack]
    exact congrFun (congrFun (hb n) p) x

end

namespace Arrow
variable {B : CxSh T} {C : CxSh R}
variable (u : A.Arrow B)

lemma extractNext (n : ℕ) (q : T.pt) :
    (B.extractNext n q).comp ((u.step (n+1)).app q) =
      ((u.step n).app q).comp (A.extractNext n (u.base q)) :=
  (u.step n).extract_sky q

def dataMap (q : T.pt) (i : ℤ) : A.godData i (u.base q) →+ B.godData i q :=
  B.mkDataAdd
    (((u.app q).f i).comp dataHead)
    (fun n => (((u.step n).app q).f _).comp (dataTail n))

variable {q : T.pt}

@[simp] lemma dataHead_map (z : A.godData i (u.base q)) :
    dataHead (u.dataMap q i z) = (u.app q).f i (dataHead z) :=
  rfl

@[simp] lemma dataTail_map (n : ℕ) (z : A.godData i (u.base q)) :
    dataTail n (u.dataMap q i z) = ((u.step n).app q).f _ (dataTail (p := u.base q) n z) :=
  rfl

lemma dataOfTot_map (z : (A.cosimp.stalk (u.base q)).tot.E i) :
    B.dataOfTot q i ((u.cosimp.stalk q).tot.f i z) =
      u.dataMap q i (A.dataOfTot (u.base q) i z) := by
  refine data_ext ?_ (fun n => ?_)
  · rw [dataHead_ofTot, dataHead_map, dataHead_ofTot, Cx.Hom.f_reindex]
    exact congrArg _ (Cx.Hom.congr_f (u.extract_sky q) (Cx.Tower.eval 0 z))
  · rw [dataTail_ofTot, dataTail_map, dataTail_ofTot]
    exact Cx.Hom.congr_f (u.extractNext n q) (Cx.Tower.eval (n+1) z)

lemma dataExtract_god (z : (A.god.stalk (u.base q)).E i) :
    B.dataExtract q i ((u.god.app q).f i z) =
      u.dataMap q i (A.dataExtract (u.base q) i z) := by
  change B.dataOfTot q i (((B.godProj q).comp (u.god.app q)).f i z) = _
  rw [godProj_god]
  exact u.dataOfTot_map ((A.godProj (u.base q)).f i z)

lemma dataEval_onCochains {U : Sh S} {V : Sh T}
    (k : Sh.Piece u.base U V) (x : V q) (s : (A.cochains U).E i) :
    B.dataEval V q x i ((u.onCochains k).f i s) =
      u.dataMap q i (A.dataEval U (u.base q) (k.app q x) i s) :=
  u.dataExtract_god ((A.god.sectionEval U _ (k.app q x)).f i s)

end Arrow

namespace Hom
variable {B : CxSh S} (u : A.Hom B)

def dataMap (p : S.pt) (i : ℤ) : A.godData i p →+ B.godData i p :=
  B.mkDataAdd
    (((u.app p).f i).comp dataHead)
    (fun n => (((u.step n).app p).f _).comp (dataTail n))

@[simp] lemma dataHead_map (z : A.godData i p) :
    dataHead (u.dataMap p i z) = (u.app p).f i (dataHead z) :=
  rfl

@[simp] lemma dataTail_map (n : ℕ) (z : A.godData i p) :
    dataTail n (u.dataMap p i z) = ((u.step n).app p).f _ (dataTail n z) :=
  rfl

end Hom
end AbcDConjecture.Transcendence.CxSh
