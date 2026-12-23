/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Comonad.Algebra
public import AbcDConjecture.Transcendence.Deep.Comonad.Basic
public import AbcDConjecture.Transcendence.Geo.Cx.Actions
public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.Cx.Ops
public import AbcDConjecture.Transcendence.Geo.Topos.AbArrow
public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.AbSingle
public import AbcDConjecture.Transcendence.Geo.Topos.AbStep
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Linear
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.GodColumns

/-!
# Single coefficients in Godement cochains

If the coefficient complex presents an abelian sheaf in one degree
(`CxSh.AsSingle`), the cochains are exactly the abelian cells of that
sheaf, translated **without sign**. In particular:

* `AbSh.asSingle` for `A.single m`, `constantAsSingle` for constant
  complexes with stalk `Cx.single m P`.
* `low0`, `low1`: explicit discontinuous cochains over the whole site.
* `AbSh.constantE1`, `constantE0`, and `cycle_iff_constantE1` etc.:
  shortcuts for constant coefficients.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence
open Function

variable {S : Site} {T : Site} {K : Type*} [Ring K]
variable {m i j : ℤ} {n : ℕ}
variable {X : CxSh S} {Y : CxSh T} {A : AbSh S} {B : AbSh T}
variable {X' : CxSh S} {A' : AbSh S}
variable {U : Sh S} {V : Sh T} {U' : Sh S}

namespace CxSh

structure AsSingle (X : CxSh S) (m : ℤ) (A : AbSh S) where
  off (p : S.pt) (j : ℤ) (h : j ≠ m) : Subsingleton ((X.stalk p).E j)
  val : (X.term m).Hom A
  lift : A.Hom (X.term m)
  val_lift : val.comp lift = .id _
  lift_val : lift.comp val = .id _

namespace AsSingle

variable (a : X.AsSingle m A)

lemma isGE (a : X.AsSingle m A) : X.IsGE m := fun p j h => a.off p j h.ne

-- Below the edge
lemma subsingleton (a : X.AsSingle m A) (U : Sh S) (h : i < m) :
    Subsingleton ((X.cochains U).E i) :=
  ⟨fun _ _ => X.projCol_ext _ fun _ _ _ => (a.isGE.cell_subsingleton _ (by omega) _).allEq ..⟩

lemma projCol_bijective (a : X.AsSingle m A) (U : Sh S) (h : n + m = i) :
    Bijective (X.projCol U n h) := by
  refine ⟨fun _ _ e => X.projCol_ext U fun k j hj => ?_, X.projCol_surjective U n h⟩
  by_cases g : j = m
  · obtain rfl : k = n := by omega
    subst j
    exact e
  · exact ((X.term j).cell_subsingleton (fun p => a.off p j g) _ _).allEq ..

lemma val_cell_bijective (U : Sh S) (n : ℕ) : Bijective (a.val.cell U n) := by
  apply bijective_iff_has_inverse.mpr
  refine ⟨a.lift.cell U n, ?_, ?_⟩
  · exact fun _ => DFunLike.congr_fun (show (a.lift.cell U n).comp _ = _ from by
      rw [← AbSh.Hom.comp_cell, lift_val, AbSh.Hom.id_cell]) _
  · exact fun _ => DFunLike.congr_fun (show (a.val.cell U n).comp _ = _ from by
      rw [← AbSh.Hom.comp_cell, val_lift, AbSh.Hom.id_cell]) _

def col (U : Sh S) (n : ℕ) (h : n + m = i) :
    (X.cochains U).E i ≃+ A.Cell U n :=
  AddEquiv.ofBijective ((a.val.cell U n).comp (X.projCol U n h))
    ((a.val_cell_bijective U n).comp (a.projCol_bijective U h))

lemma col_apply (n : ℕ) (h : n + m = i) (x : (X.cochains U).E i) :
    a.col U n h x = a.val.cell U n (X.projCol U n h x) := rfl

lemma col_smul [X.Scalar K] [A.Scalar K] (hlin : a.val.Linear K)
    (n : ℕ) (h : n + m = i) (r : K) (x : (X.cochains U).E i) :
    a.col U n h (r • x) = r • a.col U n h x := by
  rw [col_apply, projCol_smul, hlin.cell, col_apply]

lemma col_d (n : ℕ) (h : n + m = i) (e : i + 1 = j) (x : (X.cochains U).E i) :
    a.col U (n + 1) (by omega) ((X.cochains U).d e x) = A.δ U n (a.col U n h x) := by
  rw [col_apply, a.isGE.projCol_succ_d_base U n h, col_apply, AbSh.Hom.δ_cell]

lemma cycle_iff (n : ℕ) (h : n + m = i) (x : (X.cochains U).E i) :
    (X.cochains U).Cycle x ↔ A.δ U n (a.col U n h x) = 0 := by
  rw [← a.col_d n h rfl, map_eq_zero_iff _ (a.col _ _ _).injective]; rfl

lemma col_into (s : (X.sectionCx U).E m) :
    a.col U 0 (by simp) ((X.intoCochains U).f m s) =
      A.aug U (a.val.onSection U s) := by
  rw [col_apply, ← projZero, projZero_into, AbSh.Hom.cell_aug]

lemma col_arrow (b : Y.AsSingle m B) (f : X.Arrow Y) (u : A.Arrow B)
    (hu : b.val.arrow.comp (f.term m) = u.comp a.val.arrow)
    (k : Sh.Piece f.base U V) (l : Sh.Piece u.base U V)
    (hk : ∀ p (e : f.base p = u.base p) x, e ▸ k.app p x = l.app p x)
    (n : ℕ) (h : n + m = i) (x) :
    b.col V n h ((f.onCochains k).f i x) = u.cell l n (a.col U n h x) := by
  rw [col_apply, Arrow.projCol_onCochains]
  exact AbSh.Arrow.square_cell hu hk _ _

/-! ## Low columns -/

def low0 : X.Rsections.E m ≃+ A.D0 :=
  (a.col _ 0 (by simp)).trans (AddEquiv.ofBijective _ A.read0_bijective)

def low1 (e : m + 1 = i) : X.Rsections.E i ≃+ A.D1 :=
  (a.col _ 1 (by omega)).trans (AddEquiv.ofBijective _ A.read1_bijective)

lemma low0_apply (x) :
    a.low0 x = A.read0 (a.col _ 0 (by simp) x) := rfl

lemma low1_apply (e : m + 1 = i) (x) :
    a.low1 e x = A.read1 (a.col _ 1 (by omega) x) := rfl

lemma low1_d (e : m + 1 = i) (x) :
    a.low1 e (X.Rsections.d e x) = A.δ0 (a.low0 x) := by
  rw [low1_apply, a.col_d 0 (by simp), AbSh.read1_δ, low0_apply]

lemma cycle_iff_low1 (e : m + 1 = i) (x : X.Rsections.E i) :
    X.Rsections.Cycle x ↔ A.δ1 (a.low1 e x) = 0 := by
  rw [a.cycle_iff 1 (by omega), low1_apply, ← AbSh.read2_δ,
    map_eq_zero_iff _ A.read2_bijective.1]

lemma low1_side (e : m + 1 = i) (x) :
    a.low1 e x = a.val.d1 (X.side e x) := by
  rw [low1_apply, col_apply, AbSh.Hom.read1_cell]; rfl

lemma low1_arrow (b : Y.AsSingle m B) (f : X.Arrow Y) (u : A.Arrow B)
    (hu : b.val.arrow.comp (f.term m) = u.comp a.val.arrow) (e : m + 1 = i) (x) :
    b.low1 e (f.rg.f i x) = u.d1 (a.low1 e x) := by
  rw [low1_side, Arrow.side_rg, ← AbSh.Hom.arrow_d1, ← AbSh.Arrow.comp_d1, hu,
    AbSh.Arrow.comp_d1, AbSh.Hom.arrow_d1, low1_side]

end AsSingle
end CxSh

namespace AbSh

/-- `single` presents the abelian sheaf. -/
def asSingle (A : AbSh S) (m : ℤ) : (A.single m).AsSingle m A where
  off _ _ h := Cx.single.subsingleton h
  val := single.val m A m
  lift := single.mk m A
  val_lift := single.val_mk A
  lift_val := single.mk_val A

lemma asSingle_val_linear [A.Scalar K] : (A.asSingle m).val.Linear K :=
  single.linear_val (n := m) A m

lemma asSingle_arrow (u : A.Arrow B) (m : ℤ) :
    (B.asSingle m).val.arrow.comp ((u.single m).term m) = u.comp (A.asSingle m).val.arrow :=
  Arrow.ext ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun _ => .refl _

lemma asSingle_col_arrow (u : A.Arrow B) (k : Sh.Piece u.base U V)
    (n : ℕ) (h : n + m = i) (x) :
    (B.asSingle m).col V n h (((u.single m).onCochains k).f i x) =
      u.cell k n ((A.asSingle m).col U n h x) :=
  (A.asSingle m).col_arrow _ _ u (asSingle_arrow u m) k k (fun _ _ _ => rfl) n h x

/-! ## Constant coefficients -/

def constantAsSingle (S : Site) (P : Type*) [AddCommGroup P] (m : ℤ) :
    (CxSh.const S (Cx.single m P)).AsSingle m (const S P) where
  off _ _ h := Cx.single.subsingleton h
  val := Hom.const S Cx.single.val
  lift := Hom.const S (Cx.single.mk m)
  val_lift := rfl
  lift_val := rfl

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]

def constantE0 (S : Site) (P : Type*) [AddCommGroup P] :
    (CxSh.const S (Cx.single 0 P)).Rsections.E 0 ≃+ (const S P).D0 :=
  (constantAsSingle S P 0).low0

def constantE1 (S : Site) (P : Type*) [AddCommGroup P] :
    (CxSh.const S (Cx.single 0 P)).Rsections.E 1 ≃+ (const S P).D1 :=
  (constantAsSingle S P 0).low1 rfl

lemma cycle_iff_constantE1 (x : (CxSh.const S (Cx.single 0 P)).Rsections.E 1) :
    (CxSh.const S (Cx.single 0 P)).Rsections.Cycle x ↔
      (const S P).δ1 (constantE1 S P x) = 0 :=
  (constantAsSingle S P 0).cycle_iff_low1 rfl x

end AbSh
end AbcDConjecture.Transcendence
