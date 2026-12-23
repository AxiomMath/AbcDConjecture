/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.MixedTate.Cell.Category
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Total cochains of a cell

For a complex-valued presheaf on `C`, a cell determines a total complex.
In total degree `n`, its component at a cell of degree `p` has internal
degree `n - p`. The horizontal differential pulls back along the entries
of the cell differential; the vertical differential carries the sign `(-1)^p`.
Morphisms of cells give contravariant maps of total complexes.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AbcDConjecture.Transcendence

universe v u w

variable {C : Type u} [Category.{v} C]

open ZArrow
open Opposite

namespace ZArrow
open FreeAbelianGroup

-- Evaluation of formal arrows on contravariant cochains
variable (P : Cᵒᵖ ⥤ Cx) {X Y Z : C}

def act : (X ⟶ℤ Y) →+ (P.obj (op Y) ⟶ P.obj (op X)) :=
  lift (fun f => P.map f.op)

@[simp] lemma act_of (f : X ⟶ Y) : act P (of f) = P.map f.op :=
  lift_apply_of _ _

@[simp] lemma act_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    act P (comp f g) = act P g ≫ act P f := by
  induction f using FreeAbelianGroup.induction_on <;> try solve
    | simp [*, Preadditive.comp_add]
  induction g using FreeAbelianGroup.induction_on <;> simp_all [Preadditive.add_comp]

lemma act_comp_apply (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) (q : ℤ) (x : (P.obj (op Z)).E q) :
    (act P (comp f g)).f q x = (act P f).f q ((act P g).f q x) := by simp

lemma act_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y))
    (q : ℤ) (x : (P.obj (op Y)).E q) :
    (act P (∑ i ∈ s, f i)).f q x = ∑ i ∈ s, (act P (f i)).f q x := by
  let ev : (P.obj (op Y) ⟶ P.obj (op X)) →+ (P.obj (op X)).E q :=
    ⟨⟨fun g => g.f q x, rfl⟩, fun _ _ => rfl⟩
  exact map_sum (ev.comp (act P)) f s

/-- Matrix evaluation identity. -/
lemma act_mat {ι κ : Type*} [Fintype ι] [Fintype κ] {Y : ι → C} {Z : κ → C}
    (f : ∀ i, X ⟶ℤ Y i) (g : ∀ i j, Y i ⟶ℤ Z j)
    (q : ℤ) (x : ∀ j, (P.obj (op (Z j))).E q) :
    ∑ j, (act P (∑ i, comp (f i) (g i j))).f q (x j) =
      ∑ i, (act P (f i)).f q (∑ j, (act P (g i j)).f q (x j)) := by
  simp_rw [act_sum_apply, act_comp_apply, map_sum]
  rw [Finset.sum_comm]

@[simp] lemma act_delta {ι : Type*} [Fintype ι] (X : ι → C) (i : ι)
    (q : ℤ) (x : ∀ j, (P.obj (op (X j))).E q) :
    ∑ j, (act P (delta X i j)).f q (x j) = x i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

end ZArrow

namespace Cell

/-- A total cochain indexed by cell and internal degree, with components zero outside the
prescribed total degree. -/
structure Cochain (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) where
  val (i : A.ι) (q : ℤ) : (P.obj (op (A.X i))).E q
  supp (i : A.ι) (q : ℤ) : A.deg i + q ≠ n → val i q = 0

variable {A B D : Cell C} {P : Cᵒᵖ ⥤ Cx.{w}} {l m n : ℤ}

namespace Cochain

lemma val_injective : Function.Injective (val : A.Cochain P n → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {x y : A.Cochain P n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  val_injective (funext fun i => funext (h i))

instance : Zero (A.Cochain P n) := ⟨⟨0, by simp⟩⟩
instance : Neg (A.Cochain P n) := ⟨fun x => ⟨-x.val, fun i q h => by simp [x.supp i q h]⟩⟩
instance : Add (A.Cochain P n) := ⟨fun x y => ⟨x.val + y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance : Sub (A.Cochain P n) := ⟨fun x y => ⟨x.val - y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance : SMul ℕ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance : SMul ℤ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance : AddCommGroup (A.Cochain P n) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma val_zero (i q) : (0 : A.Cochain P n).val i q = 0 := rfl
@[simp] lemma val_add (x y : A.Cochain P n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : A.Cochain P n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : A.Cochain P n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

/-- Matrix action, with degree supplied by a support condition. -/
def mat (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0) :
    B.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => ∑ j, (act P (f i j)).f q (x.val j q), fun i q hi =>
    Finset.sum_eq_zero fun j _ => by
      by_cases hj : B.deg j + q = m
      · simp [h i j (by omega)]
      · simp [x.supp j q hj]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

@[simp] lemma val_mat (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (x : B.Cochain P m) (i q) :
    (mat f h x).val i q = ∑ j, (act P (f i j)).f q (x.val j q) := rfl

/-- Vertical differential. -/
def vert (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => ((A.deg i).negOnePow : ℤ) •
    (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)),
    fun i q hn => by simp [x.supp i (q - 1) (by omega)]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; ext; simp [smul_add]

@[simp] lemma val_vert (h : m + 1 = n) (x : A.Cochain P m) (i q) :
    (vert h x).val i q = ((A.deg i).negOnePow : ℤ) •
      (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)) := rfl

lemma vert_vert (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (vert h x) = 0 := by ext; simp

lemma vert_mat {m' n' : ℤ} (hm : m + 1 = m') (hn : n + 1 = n')
    (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (h' : ∀ i j, A.deg i - B.deg j ≠ n' - m' → f i j = 0)
    (x : B.Cochain P m) :
    vert hn (mat f h x) = ((n - m).negOnePow : ℤ) • mat f h' (vert hm x) := by
  ext i q
  simp only [val_vert, val_mat, val_zsmul, map_zsmul, map_sum,
    Cx.Hom.comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : A.deg i - B.deg j = n - m
  · rw [← mul_smul, ← Units.val_mul, ← Int.negOnePow_add, (by omega : n - m + B.deg j = A.deg i)]
  · simp [h i j hj]

def horiz (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n :=
  mat A.d (fun _ _ _ => A.d_deg _ _ (by omega))

lemma horiz_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    horiz g (horiz h x) = 0 := by
  ext
  simp only [horiz, val_mat]
  rw [← act_mat]
  simp

lemma vert_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (horiz h x) = -horiz g (vert h x) := by
  unfold horiz
  convert vert_mat h g A.d (fun _ _ _ => A.d_deg _ _ (by omega))
    (fun _ _ _ => A.d_deg _ _ (by omega)) x using 1
  rw [show m - l = 1 by omega, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul]

end Cochain
open Cochain

/-- Total cochains on a cell for a presheaf complex. -/
@[implicit_reducible] def coh (A : Cell C) (P : Cᵒᵖ ⥤ Cx) : Cx where
  E n := .of (A.Cochain P n)
  d h := show A.Cochain P _ →+ A.Cochain P _ from horiz h + vert h
  d_d {i j k} h g x := by
    change A.Cochain P i at x
    simp [vert_vert, horiz_horiz, vert_horiz]

@[ext] lemma coh_ext {x y : (A.coh P).E n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  Cochain.ext h

@[simp] lemma val_zero (i q) : (0 : (A.coh P).E n).val i q = 0 := rfl
@[simp] lemma val_add (x y : (A.coh P).E n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : (A.coh P).E n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : (A.coh P).E n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

def ev (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) (i : A.ι) (q : ℤ) :
    (A.coh P).E n →+ (P.obj (op (A.X i))).E q where
  toFun x := x.val i q
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma ev_apply (x : (A.coh P).E n) (i q) : A.ev P n i q x = x.val i q := rfl

@[simp] lemma val_sum {ι : Type*} (s : Finset ι) (x : ι → (A.coh P).E n) (i q) :
    (∑ a ∈ s, x a).val i q = ∑ a ∈ s, (x a).val i q := map_sum (A.ev P n i q) x s

lemma val_d (h : m + 1 = n) (x : (A.coh P).E m) (i q) :
    ((A.coh P).d h x).val i q =
      ∑ j, (act P (A.d i j)).f q (x.val j q) +
      ((A.deg i).negOnePow : ℤ) • (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q-1)) :=
  rfl

lemma val_d' (h : m + 1 = n) (x : (A.coh P).E m) (i) {q q' : ℤ} (hq : q + 1 = q') :
    ((A.coh P).d h x).val i q' =
      ∑ j, (act P (A.d i j)).f q' (x.val j q') +
      ((A.deg i).negOnePow : ℤ) • (P.obj (op (A.X i))).d hq (x.val i q) := by
  obtain rfl : q = q' - 1 := by omega
  rfl

variable (P)

def Cochain.pull (f : A ⟶ B) (n : ℤ) : B.Cochain P n →+ A.Cochain P n :=
  mat f.f (fun _ _ _ => f.f_deg _ _ (by omega))

lemma Cochain.vert_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    vert h (pull P f m x) = pull P f n (vert h x) := by
  unfold pull
  convert vert_mat h h f.f (fun _ _ _ => f.f_deg _ _ (by omega))
    (fun _ _ _ => f.f_deg _ _ (by omega)) x using 1
  rw [sub_self, Int.negOnePow_zero, Units.val_one, one_smul]

lemma Cochain.horiz_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    horiz h (pull P f m x) = pull P f n (horiz h x) := by
  ext
  simp only [horiz, pull, val_mat]
  rw [← act_mat, ← act_mat]
  simp_rw [f.comm]

/-- Pullback of cochains. -/
def pull (f : A ⟶ B) : B.coh P ⟶ A.coh P where
  f n := Cochain.pull P f n
  comm h x :=
    show horiz h (Cochain.pull P f _ x) + vert h (Cochain.pull P f _ x) =
      Cochain.pull P f _ (horiz h x + vert h x) from
    by rw [map_add, horiz_pull, vert_pull]

lemma val_pull (f : A ⟶ B) (x : (B.coh P).E n) (i q) :
    ((Cell.pull P f).f n x).val i q = ∑ j, (act P (f.f i j)).f q (x.val j q) := rfl

@[simp] lemma pull_id (A : Cell C) : pull P (𝟙 A) = 𝟙 _ := by
  ext; simp [val_pull]

@[simp] lemma pull_comp (f : A ⟶ B) (g : B ⟶ D) :
    pull P (f ≫ g) = pull P g ≫ pull P f := by
  ext
  simp only [val_pull, comp_f, Cx.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [act_mat]

@[simp] lemma pull_zero : pull P (0 : A ⟶ B) = 0 := by
  ext; simp [val_pull]

@[simp] lemma pull_add (f g : A ⟶ B) :
    pull P (f + g) = pull P f + pull P g := by
  ext; simp [val_pull, Finset.sum_add_distrib]

def pullAdd : (A ⟶ B) →+ (B.coh P ⟶ A.coh P) where
  toFun := pull P
  map_zero' := pull_zero P
  map_add' := pull_add P

@[simp] lemma pullAdd_apply (f : A ⟶ B) : pullAdd P f = pull P f := rfl

@[simp] lemma pull_neg (f : A ⟶ B) : pull P (-f) = -pull P f :=
  map_neg (pullAdd P) f

@[simp] lemma pull_sub (f g : A ⟶ B) : pull P (f - g) = pull P f - pull P g :=
  map_sub (pullAdd P) f g

@[simp] lemma pull_nsmul (n : ℕ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_nsmul (pullAdd P) n f

@[simp] lemma pull_zsmul (n : ℤ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_zsmul (pullAdd P) n f

def cohFunctor : (Cell C)ᵒᵖ ⥤ Cx where
  obj A := A.unop.coh P
  map f := pull P f.unop
  map_id _ := pull_id P _
  map_comp _ _ := pull_comp P _ _

def pullIso (e : A ≅ B) : B.coh P ≅ A.coh P where
  hom := pull P e.hom
  inv := pull P e.inv
  hom_inv_id := by rw [← pull_comp, e.inv_hom_id, pull_id]
  inv_hom_id := by rw [← pull_comp, e.hom_inv_id, pull_id]

@[simp] lemma pullIso_hom (e : A ≅ B) : (pullIso P e).hom = pull P e.hom := rfl
@[simp] lemma pullIso_inv (e : A ≅ B) : (pullIso P e).inv = pull P e.inv := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (pull P f) := (pullIso P (asIso f)).isIso_hom

end Cell
end AbcDConjecture.Transcendence
