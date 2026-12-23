/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Lisse.Near
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite products of sheaf modules

Products of sheaves of modules have the pointwise products as stalks in this setting. The
projections determine morphisms into the product.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.ModSh

variable {X : Site} {R : RingSh X}
variable {ι : Type*} [Finite ι]

section Pi

@[implicit_reducible] def piImpl (M : ι → ModSh R) : ModSh R where
  stalk p := ∀ i, M i p
  sheets := Sheets.pi fun i ↦ (M i).sheets
  good_zero i := (M i).good_zero
  good_neg hx i := (M i).good_neg (hx i)
  good_add hx hy i := (M i).good_add (hx i) (hy i)
  good_smul ha hx i := (M i).good_smul ha (hx i)

abbrev pi (M : ι → ModSh R) : ModSh R :=
  { piImpl M with
    stalk := fun p ↦ ∀ i, M i p
    instAddCommGroup := fun p ↦ inferInstanceAs (AddCommGroup (∀ i, M i p))
    instModule := fun p ↦ inferInstanceAs (Module (R p) (∀ i, M i p)) }

variable (M : ι → ModSh R)
lemma sheets_pi : (pi M).sheets = Sheets.pi fun i ↦ (M i).sheets := rfl

def proj (i : ι) : (pi M).Hom (M i) where
  stalk _ := LinearMap.proj i
  good _ _ h := h i

@[simp] lemma proj_stalk (i : ι) (p : X.pt) :
    proj M i p = LinearMap.proj i := rfl

def single [DecidableEq ι] (i : ι) : (M i).Hom (pi M) where
  stalk p := LinearMap.single (R p) (fun j ↦ M j p) i
  good U _ h j := by
    by_cases e : j = i
    · subst j
      simpa only [LinearMap.coe_single, Pi.single_eq_same] using h
    · have hzero : (M j).Good (U := U) (fun _ _ ↦ 0) := (M j).good_zero
      simpa only [LinearMap.coe_single, Pi.single_eq_of_ne e] using hzero

@[simp] lemma single_stalk [DecidableEq ι] (i : ι) (p : X.pt) :
    single M i p = LinearMap.single (R p) (fun j ↦ M j p) i := rfl

variable {M} {N : ModSh R} {M' : ι → ModSh R}

def Hom.pi (f : ∀ i, N.Hom (M i)) : N.Hom (ModSh.pi M) where
  stalk p := LinearMap.pi (fun i ↦ f i p)
  good _ _ h i := (f i).good h

@[simp] lemma Hom.pi_stalk (f : ∀ i, N.Hom (M i)) (p : X.pt) :
    Hom.pi f p = LinearMap.pi (fun i ↦ f i p) := rfl

@[simp] lemma proj_pi (f : ∀ i, N.Hom (M i)) (i : ι) :
    (proj M i).comp (Hom.pi f) = f i := by ext; rfl

@[simp] lemma Hom.sum_stalk {P : ModSh R} {α : Type*} (s : Finset α) (f : α → N.Hom P) (p : X.pt) :
    (∑ a ∈ s, f a) p = ∑ a ∈ s, f a p :=
  map_sum (stalkAddHom p) f s

def Hom.lsum (f : ∀ i, (M i).Hom N) : (ModSh.pi M).Hom N :=
  letI := Fintype.ofFinite ι
  ∑ i, (f i).comp (proj M i)

lemma Hom.lsum_stalk [Fintype ι] (f : ∀ i, (M i).Hom N) (p : X.pt) :
    Hom.lsum f p = ∑ i, (f i p).comp (LinearMap.proj i) := by
  unfold Hom.lsum
  rw [Subsingleton.elim (Fintype.ofFinite ι) (inferInstance : Fintype ι)]
  simp

lemma Hom.lsum_apply [Fintype ι] (f : ∀ i, (M i).Hom N) (p : X.pt) (x : ModSh.pi M p) :
    Hom.lsum f p x = ∑ i, f i p (x i) := by
  simp [Hom.lsum_stalk]

@[simp] lemma Hom.lsum_single [DecidableEq ι] (f : ∀ i, (M i).Hom N) (i : ι) :
    (Hom.lsum f).comp (single M i) = f i := by
  let := Fintype.ofFinite ι
  ext p x
  rw [comp_stalk, LinearMap.comp_apply, Hom.lsum_apply, Finset.sum_eq_single i] <;> simp +contextual

def Hom.piMap (f : ∀ i, (M i).Hom (M' i)) : (ModSh.pi M).Hom (ModSh.pi M') where
  stalk p := LinearMap.piMap (fun i ↦ f i p)
  good _ _ h i := (f i).good (h i)

@[simp] lemma Hom.piMap_stalk (f : ∀ i, (M i).Hom (M' i)) (p : X.pt) :
    Hom.piMap f p = LinearMap.piMap (fun i ↦ f i p) := rfl

def Equiv.piCongrRight (f : ∀ i, (M i).Equiv (M' i)) : (pi M).Equiv (pi M') where
  stalk p := LinearEquiv.piCongrRight (fun i ↦ f i p)
  good _ _ h i := (f i).good (h i)

@[simp] lemma Equiv.piCongrRight_stalk (f : ∀ i, (M i).Equiv (M' i)) (p : X.pt) :
    Equiv.piCongrRight f p = LinearEquiv.piCongrRight (fun i ↦ f i p) := rfl

section

variable (M) {D : X.pt → Type*} (d : Sheets D)

def piOver : (pi M).Over d ≃ₗ[R.Over d] (∀ i, (M i).Over d) where
  __ := LinearMap.pi (fun i ↦ (proj M i).over d)
  invFun s := ⟨fun p x i ↦ s i p x, fun _ _ h i ↦ (s i).map h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def piSections : (pi M).Sections ≃ₗ[R.Sections] (∀ i, (M i).Sections) :=
  piOver M _

def piSec (U : X.Obj) : (pi M).Sec U ≃ₗ[R.Sec U] (∀ i, (M i).Sec U) :=
  piOver M _

@[simp] lemma piOver_apply (s : (pi M).Over d) (i p x) : piOver M d s i p x = s p x i := rfl
@[simp] lemma piOver_symm_apply (s : ∀ i, (M i).Over d) (p x i) :
    (piOver M d).symm s p x i = s i p x := rfl

@[simp] lemma piSections_apply (s : (pi M).Sections) (i p x) :
    piSections M s i p x = s p x i := rfl
@[simp] lemma piSections_symm_apply (s : ∀ i, (M i).Sections) (p x i) :
    (piSections M).symm s p x i = s i p x := rfl

@[simp] lemma piSec_apply (U) (s : (pi M).Sec U) (i p x) :
    piSec M U s i p x = s p x i := rfl
@[simp] lemma piSec_symm_apply (U) (s : ∀ i, (M i).Sec U) (p x i) :
    (piSec M U).symm s p x i = s i p x := rfl

end

variable {Y : Site} {S : RingSh Y} {f : Geom X Y} {φ : RingSh.Map f S R}
  {B : ModSh S} {A : ι → ModSh S}

def Map.pi (g : ∀ i, Map φ B (M i)) : Map φ B (ModSh.pi M) where
  stalk p := {
    toFun x i := g i p x
    map_add' _ _ := funext fun i ↦ map_add (g i p) _ _
    map_smul' _ _ := funext fun i ↦ (g i p).map_smulₛₗ _ _ }
  good _ _ h i := (g i).good h

def Map.piMap (g : ∀ i, Map φ (A i) (M i)) : Map φ (ModSh.pi A) (ModSh.pi M) :=
  Map.pi fun i ↦ (g i).precomp (proj A i)

@[simp] lemma Map.pi_apply (g : ∀ i, Map φ B (M i)) (p : X.pt) (x : B (f p)) (i : ι) :
    Map.pi g p x i = g i p x := rfl

@[simp] lemma Map.piMap_apply (g : ∀ i, Map φ (A i) (M i)) (p : X.pt)
    (x : ModSh.pi A (f p)) (i : ι) :
    Map.piMap g p x i = g i p (x i) := rfl

end Pi

section Prod

variable (M : ModSh R) (N : ModSh R)

@[implicit_reducible] def prodImpl : ModSh R where
  stalk p := M p × N p
  sheets := M.sheets.prod N.sheets
  good_zero := ⟨M.good_zero, N.good_zero⟩
  good_add hx hy := ⟨M.good_add hx.1 hy.1, N.good_add hx.2 hy.2⟩
  good_neg hx := ⟨M.good_neg hx.1, N.good_neg hx.2⟩
  good_smul ha hx := ⟨M.good_smul ha hx.1, N.good_smul ha hx.2⟩

abbrev prod : ModSh R :=
  { prodImpl M N with
    stalk := fun p ↦ M p × N p
    instAddCommGroup := fun p ↦ inferInstanceAs (AddCommGroup (M p × N p))
    instModule := fun p ↦ inferInstanceAs (Module (R p) (M p × N p)) }

def fst : (M.prod N).Hom M where
  stalk _ := LinearMap.fst _ _ _
  good := M.sheets.map_fst _

def snd : (M.prod N).Hom N where
  stalk _ := LinearMap.snd _ _ _
  good := M.sheets.map_snd _

@[simp] lemma fst_stalk (p : X.pt) : M.fst N p = LinearMap.fst _ _ _ := rfl
@[simp] lemma snd_stalk (p : X.pt) : M.snd N p = LinearMap.snd _ _ _ := rfl

def inl : M.Hom (M.prod N) where
  stalk _ := LinearMap.inl _ _ _
  good _ _ h := ⟨h, N.good_zero⟩

def inr : N.Hom (M.prod N) where
  stalk _ := LinearMap.inr _ _ _
  good _ _ h := ⟨M.good_zero, h⟩

@[simp] lemma inl_stalk (p : X.pt) : M.inl N p = LinearMap.inl _ _ _ := rfl
@[simp] lemma inr_stalk (p : X.pt) : M.inr N p = LinearMap.inr _ _ _ := rfl

variable {M N} {P : ModSh R} {Q : ModSh R}

def Hom.prod (f : P.Hom M) (g : P.Hom N) : P.Hom (M.prod N) where
  stalk p := (f p).prod (g p)
  good _ _ h := ⟨f.good h, g.good h⟩

def Hom.coprod (f : M.Hom P) (g : N.Hom P) : (M.prod N).Hom P where
  stalk p := (f p).coprod (g p)
  good _ _ h := P.good_add (f.good h.1) (g.good h.2)

def Hom.prodMap (f : M.Hom P) (g : N.Hom Q) : (M.prod N).Hom (P.prod Q) where
  stalk p := (f p).prodMap (g p)
  good _ _ h := ⟨f.good h.1, g.good h.2⟩

def Equiv.prodCongr (f : M.Equiv P) (g : N.Equiv Q) : (M.prod N).Equiv (P.prod Q) where
  stalk p := (f p).prodCongr (g p)
  good _ _ h := ⟨f.good h.1, g.good h.2⟩

@[simp] lemma Hom.prod_stalk (f : P.Hom M) (g : P.Hom N) (p : X.pt) :
    f.prod g p = (f p).prod (g p) := rfl

@[simp] lemma Hom.coprod_stalk (f : M.Hom P) (g : N.Hom P) (p : X.pt) :
    f.coprod g p = (f p).coprod (g p) := rfl

@[simp] lemma Hom.prodMap_stalk (f : M.Hom P) (g : N.Hom Q) (p : X.pt) :
    f.prodMap g p = (f p).prodMap (g p) := rfl

@[simp] lemma Equiv.prodCongr_stalk (f : M.Equiv P) (g : N.Equiv Q) (p : X.pt) :
    f.prodCongr g p = (f p).prodCongr (g p) := rfl

@[simp] lemma fst_prod (f : P.Hom M) (g : P.Hom N) : (M.fst N).comp (f.prod g) = f := by
  ext; rfl
@[simp] lemma snd_prod (f : P.Hom M) (g : P.Hom N) : (M.snd N).comp (f.prod g) = g := by
  ext; rfl
@[simp] lemma Hom.coprod_inl (f : M.Hom P) (g : N.Hom P) :
    (f.coprod g).comp (M.inl N) = f := by ext; simp
@[simp] lemma Hom.coprod_inr (f : M.Hom P) (g : N.Hom P) :
    (f.coprod g).comp (M.inr N) = g := by ext; simp

section

variable (M N) {D : X.pt → Type*} (d : Sheets D)

def prodOver : (M.prod N).Over d ≃ₗ[R.Over d] M.Over d × N.Over d where
  __ := ((M.fst N).over d).prod ((M.snd N).over d)
  invFun s := ⟨fun p x ↦ (s.1 p x, s.2 p x), fun _ _ h ↦ ⟨s.1.map h, s.2.map h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def prodSections : (M.prod N).Sections ≃ₗ[R.Sections] M.Sections × N.Sections :=
  prodOver M N _

def prodSec (U : X.Obj) : (M.prod N).Sec U ≃ₗ[R.Sec U] M.Sec U × N.Sec U :=
  prodOver M N _

@[simp] lemma prodOver_fst (s : (M.prod N).Over d) (p x) :
    (M.prodOver N d s).1 p x = (s p x).1 := rfl
@[simp] lemma prodOver_snd (s : (M.prod N).Over d) (p x) :
    (M.prodOver N d s).2 p x = (s p x).2 := rfl
@[simp] lemma prodOver_symm_apply (s : M.Over d × N.Over d) (p x) :
    (M.prodOver N d).symm s p x = (s.1 p x, s.2 p x) := rfl

@[simp] lemma prodSections_fst (s : (M.prod N).Sections) (p x) :
    (M.prodSections N s).1 p x = (s p x).1 := rfl
@[simp] lemma prodSections_snd (s : (M.prod N).Sections) (p x) :
    (M.prodSections N s).2 p x = (s p x).2 := rfl
@[simp] lemma prodSections_symm_apply (s : M.Sections × N.Sections) (p x) :
    (M.prodSections N).symm s p x = (s.1 p x, s.2 p x) := rfl

@[simp] lemma prodSec_fst (U) (s : (M.prod N).Sec U) (p x) :
    (M.prodSec N U s).1 p x = (s p x).1 := rfl
@[simp] lemma prodSec_snd (U) (s : (M.prod N).Sec U) (p x) :
    (M.prodSec N U s).2 p x = (s p x).2 := rfl
@[simp] lemma prodSec_symm_apply (U) (s : M.Sec U × N.Sec U) (p x) :
    (M.prodSec N U).symm s p x = (s.1 p x, s.2 p x) := rfl

end

variable {Y : Site} {S : RingSh Y} {f : Geom X Y} {φ : RingSh.Map f S R}
  {A : ModSh S} {B : ModSh S}

def Map.prod (g : Map φ A M) (h : Map φ A N) : Map φ A (M.prod N) where
  stalk p := {
    toFun x := (g p x, h p x)
    map_add' _ _ := Prod.ext (map_add (g p) _ _) (map_add (h p) _ _)
    map_smul' _ _ := Prod.ext ((g p).map_smulₛₗ _ _) ((h p).map_smulₛₗ _ _) }
  good _ _ hx := ⟨g.good hx, h.good hx⟩

def Map.prodMap (g : Map φ A M) (h : Map φ B N) : Map φ (A.prod B) (M.prod N) :=
  (g.precomp (A.fst B)).prod (h.precomp (A.snd B))

@[simp] lemma Map.prod_apply (g : Map φ A M) (h : Map φ A N) (p : X.pt) (x : A (f p)) :
    g.prod h p x = (g p x, h p x) := rfl

@[simp] lemma Map.prodMap_apply (g : Map φ A M) (h : Map φ B N) (p : X.pt)
    (x : A.prod B (f p)) :
    g.prodMap h p x = (g p x.1, h p x.2) := rfl

end Prod

end AbcDConjecture.Transcendence.ModSh
