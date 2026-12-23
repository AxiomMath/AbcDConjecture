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
public import AbcDConjecture.Transcendence.Geo.Cx.Pairing
public import AbcDConjecture.Transcendence.Geo.Cx.Semi
public import AbcDConjecture.Transcendence.Geo.Cx.Shift
public import AbcDConjecture.Transcendence.Geo.Cx.Tower
public import AbcDConjecture.Transcendence.Geo.Topos.AbArrow
public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Linear
public import AbcDConjecture.Transcendence.Geo.Topos.Semi
public import AbcDConjecture.Transcendence.Geo.Topos.Step
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Ring.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.AbStep

/-!
# Projections of Godement hypercochains

A total cochain of degree `i` consists, in column `n`, of a cochain in the `n`th Godement stage of
the term of degree `i − n`. The total differential combines the horizontal and signed vertical
differentials. For bounded-below input this describes the terms and cohomology at the lower edge.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.CxSh
open Function (Injective Surjective Bijective)
open Cx.Tower (eval vdeg)

variable {S : Site} {T : Site} {K : Type*} [Ring K]
variable (A : CxSh S) (U : Sh S) {U' : Sh S}
variable {i j k : ℤ}

def projCol (n : ℕ) (h : n + j = i) :
    (A.cochains U).E i →+ (A.term j).Cell U n :=
  ((((A.step n).sectionCx U).reindex (i := vdeg i n) (by unfold vdeg; omega : vdeg i n = j)).comp
    (eval n)).comp ((A.cochainUnpack U).f i)

lemma projCol_apply (n : ℕ) (h : n + j = i) (x) :
    A.projCol U n h x = ((A.step n).sectionCx U).reindex
      (by unfold vdeg; omega : vdeg i n = j) (eval n ((A.cochainUnpack U).f i x)) := rfl

lemma projCol_ext {x y : (A.cochains U).E i}
    (h : ∀ (n : ℕ) (j : ℤ) (e : n + j = i),
      A.projCol U n e x = A.projCol U n e y) : x = y :=
  (A.cochainUnpack_bijective U i).1 (Cx.Tower.tot_ext fun n =>
    h n (vdeg i n) (by unfold vdeg; omega))

def inclCol (n : ℕ) (h : n + j = i) :
    (A.term j).Cell U n →+ (A.cochains U).E i :=
  ((A.cochainPack U).f i).comp
    ((A.cosimp.sec U).tower.entry n (by unfold vdeg; omega : j = vdeg i n))

@[simp] lemma projCol_inclCol (n : ℕ) (h : n + j = i) (y) :
    A.projCol U n h (A.inclCol U n h y) = y := by
  rw [projCol_apply, inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack,
    Cx.Tower.eval_entry, Cx.reindex_reindex, Cx.reindex_refl]

lemma projCol_inclCol_ne {m n : ℕ} (hne : m ≠ n) (g : m + k = i) (h : n + j = i) (y) :
    A.projCol U m g (A.inclCol U n h y) = 0 := by
  rw [projCol_apply, inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack,
    Cx.Tower.eval_entry_ne hne, map_zero]

lemma projCol_surjective (n : ℕ) (h : n + j = i) : Surjective (A.projCol U n h) :=
  fun y => ⟨_, A.projCol_inclCol U n h y⟩

@[simp] lemma projCol_smul [A.Scalar K] (n : ℕ) (h : n + j = i) (r : K) (x) :
    A.projCol U n h (r • x) = r • A.projCol U n h x := by
  rw [projCol_apply, cochainUnpack_linear, Cx.Tower.eval_smul, Cx.reindex_smul]
  rfl

@[simp] lemma projCol_reindex (n : ℕ) (g : n + j = i) (h : k = i) (x) :
    A.projCol U n g ((A.cochains U).reindex h x) = A.projCol U n (g.trans h.symm) x := by
  cases h; rfl

/-! ## Differential -/

lemma step_section_d (n : ℕ) (h : i + 1 = j) :
    ((A.step n).sectionCx U).d h = (A.d h).cell U n := rfl

lemma projCol_zero_d (h : i + 1 = j) (x) :
    A.projCol U 0 (by simp : ((0 : ℕ) : ℤ) + j = j) ((A.cochains U).d h x) =
      (A.d h).cell U 0 (A.projCol U 0 (by simp) x) := by
  rw [projCol_apply, ← Cx.Hom.comm, Cx.Tower.eval_zero_d, Cx.reindex_d,
    projCol_apply, ← step_section_d, Cx.d_reindex]

lemma projCol_succ_d {q : ℤ} (n : ℕ) (e : n + k = i) (g : q + 1 = k)
    (h : i + 1 = j) (x) :
    A.projCol U (n + 1) (by omega : _ + k = j) ((A.cochains U).d h x) =
      (A.term k).δ U n (A.projCol U n e x) -
        Cx.sign n • (A.d g).cell U (n + 1) (A.projCol U (n + 1) (by omega) x) := by
  rw [projCol_apply, ← Cx.Hom.comm, Cx.Tower.eval_succ_d, map_sub, map_zsmul,
    Cx.reindex_reindex, Cx.reindex_d]
  rw [← tower_d_f, projCol_apply, Cx.Hom.f_reindex,
    projCol_apply, ← step_section_d, Cx.d_reindex]
  rfl

/-! ## Naturality -/

variable {A U}

lemma Arrow.projCol_onCochains {B : CxSh T} {V : Sh T} (u : A.Arrow B)
    (l : Sh.Piece u.base U V) (n : ℕ) (h : n + j = i) (x) :
    B.projCol V n h ((u.onCochains l).f i x) =
      (u.term j).cell l n (A.projCol U n h x) := by
  have e := Cx.Hom.congr_f (u.unpack_onCochains l) x
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply] at e
  obtain rfl : j = vdeg i n := by unfold vdeg; omega
  rw [projCol_apply, e, Cx.Semi.Hom.eval_tot]
  rfl

variable (A)

variable (U)

/-- Leftmost column. -/
def projZero (i : ℤ) : (A.cochains U).E i →+ (A.term i).Cell U 0 :=
  A.projCol U 0 (by simp)

lemma intoCochains_f_apply (s : (A.sectionCx U).E i) :
    (A.intoCochains U).f i s =
      A.inclCol U 0 (by simp) ((A.term i).aug U s) := by
  apply (A.cochainUnpack_bijective U i).1
  rw [inclCol, AddMonoidHom.comp_apply, cochainUnpack_pack]
  exact Cx.Hom.congr_f (A.cochainUnpack_into U) s

lemma projZero_into (i : ℤ) (s) :
    A.projZero U i ((A.intoCochains U).f i s) = (A.term i).aug U s := by
  rw [projZero, intoCochains_f_apply, projCol_inclCol]

lemma projCol_succ_into (n : ℕ) (h : ((n + 1 : ℕ) : ℤ) + j = i) (s) :
    A.projCol U (n + 1) h ((A.intoCochains U).f i s) = 0 := by
  rw [intoCochains_f_apply, A.projCol_inclCol_ne U (Nat.succ_ne_zero n)]

lemma intoCochains_f_injective (i : ℤ) : Injective ((A.intoCochains U).f i) :=
  fun _ _ e => (A.term i).aug_injective U (by rw [← projZero_into, ← projZero_into, e])

/-! ## Low columns -/

variable {A} {b : ℤ}

lemma IsGE.cell_subsingleton (ha : A.IsGE b) (U : Sh S) (h : i < b) (n : ℕ) :
    Subsingleton ((A.term i).Cell U n) :=
  (A.term i).cell_subsingleton (fun p => ha p i h) U n

lemma IsGE.projZero_bijective (ha : A.IsGE b) (U : Sh S) :
    Bijective (A.projZero U b) := by
  refine ⟨fun x y e => A.projCol_ext U fun n j h => ?_, A.projCol_surjective U 0 _⟩
  cases n with
  | zero =>
    obtain rfl : j = b := by omega
    exact e
  | succ n => exact (ha.cell_subsingleton U (by omega) _).allEq ..

lemma IsGE.projCol_succ_d_base (ha : A.IsGE b) (U : Sh S) (n : ℕ)
    (e : n + b = i) (h : i + 1 = j) (x) :
    A.projCol U (n + 1) (by omega : _ + b = j) ((A.cochains U).d h x) =
      (A.term b).δ U n (A.projCol U n e x) := by
  have hz : A.projCol U (n + 1) (by omega : _ + (b - 1) = i) x = 0 :=
    (ha.cell_subsingleton U (by omega) _).allEq ..
  rw [A.projCol_succ_d U n e (sub_add_cancel b 1), hz, map_zero, smul_zero, sub_zero]

lemma exists_intoCochains (ha : A.IsGE b) (h : b + 1 = i)
    (y : (A.cochains U).E b) {s}
    (hy : (A.cochains U).d h y = (A.intoCochains U).f i s) :
    ∃ x, (A.intoCochains U).f b x = y ∧ (A.sectionCx U).d h x = s := by
  obtain ⟨x, hx⟩ := ((A.term b).exact_aug U (A.projZero U b y)).mp (by
    rw [projZero, ← ha.projCol_succ_d_base U 0 _ h, hy, projCol_succ_into])
  have e : (A.intoCochains U).f b x = y :=
    (ha.projZero_bijective U).1 ((A.projZero_into U b x).trans hx)
  exact ⟨x, e, A.intoCochains_f_injective U i (by rw [← Cx.Hom.comm, e, hy])⟩

lemma intoCochains_injective_H (ha : A.IsGE b) (U : Sh S) (e : b + 1 = i) :
    Injective ((A.intoCochains U).H i) := by
  refine (Cx.Hom.H_inj_iff ..).mpr fun s _ hs => ?_
  obtain ⟨y, hy⟩ := (Cx.bdry_iff e _).mp hs
  obtain ⟨x, _, hx⟩ := exists_intoCochains U ha e y hy
  exact (Cx.bdry_iff e _).mpr ⟨x, hx⟩

lemma intoCochains_bijective_H (ha : A.IsGE b) (U : Sh S) :
    Bijective ((A.intoCochains U).H b) := by
  refine ⟨intoCochains_injective_H (fun p i h => ha p i (by omega)) U (sub_add_cancel b 1),
    (Cx.Hom.H_surj_iff ..).mpr fun y hy => ?_⟩
  obtain ⟨x, e, hx⟩ := exists_intoCochains U ha rfl y (hy.trans (map_zero _).symm)
  exact ⟨x, hx, by rw [e, sub_self]; exact Cx.bdry_zero⟩

/-! ## Global low cochains -/

variable (A)

def front (i : ℤ) : A.Rsections.E i →+ (A.term i).D0 :=
  (A.term i).read0.comp (A.projZero _ i)

def side (h : i + 1 = j) : A.Rsections.E j →+ (A.term i).D1 :=
  (A.term i).read1.comp (A.projCol _ 1 (by omega))

lemma exists_front_side (h : i + 1 = j) (a : (A.term j).D0) (z : (A.term i).D1) :
    ∃ x, A.front j x = a ∧ A.side h x = z := by
  obtain ⟨s, rfl⟩ := (A.term j).read0_bijective.2 a
  obtain ⟨t, rfl⟩ := (A.term i).read1_bijective.2 z
  refine ⟨A.inclCol _ 0 (by omega) s + A.inclCol _ 1 (by omega) t, ?_, ?_⟩
  · rw [front, projZero, AddMonoidHom.comp_apply, map_add, projCol_inclCol,
      A.projCol_inclCol_ne _ (by decide), add_zero]
  · rw [side, AddMonoidHom.comp_apply, map_add, projCol_inclCol,
      A.projCol_inclCol_ne _ (by decide), zero_add]

variable {A}

private lemma front_side_ext (h : i + 1 = j) {x y : A.Rsections.E j}
    (he : A.front j x = A.front j y) (hs : A.side h x = A.side h y)
    (ht : ∀ (n : ℕ) (k : ℤ) (g : ((n + 2 : ℕ) : ℤ) + k = j),
      A.projCol _ (n + 2) g x = A.projCol _ (n + 2) g y) :
    x = y := by
  refine A.projCol_ext _ fun n k e => ?_
  match n with
  | 0 =>
    obtain rfl : k = j := by omega
    exact (A.term k).read0_bijective.1 he
  | 1 =>
    obtain rfl : k = i := by omega
    exact (A.term k).read1_bijective.1 hs
  | n + 2 => exact ht n k e

namespace IsGE

lemma low_ext (ha : A.IsGE b) (h : b + 1 = i) {x y : A.Rsections.E i}
    (he : A.front i x = A.front i y) (hs : A.side h x = A.side h y) :
    x = y :=
  front_side_ext h he hs fun _ _ _ => (ha.cell_subsingleton _ (by omega) _).allEq ..

def packLow (ha : A.IsGE b) (g : b + 1 = i) :
    (A.term i).D0 × (A.term b).D1 ≃+ A.Rsections.E i :=
  (AddEquiv.ofBijective ((A.front i).prod (A.side g)) (by
    constructor
    · intro x y h
      exact ha.low_ext g (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rintro ⟨a, z⟩
      obtain ⟨x, h, k⟩ := A.exists_front_side g a z
      exact ⟨x, Prod.ext h k⟩)).symm

@[simp] lemma front_packLow (ha : A.IsGE b) (g : b + 1 = i) (p) :
    A.front i (ha.packLow g p) = p.1 :=
  congrArg Prod.fst ((ha.packLow g).symm_apply_apply p)

@[simp] lemma side_packLow (ha : A.IsGE b) (g : b + 1 = i) (p) :
    A.side g (ha.packLow g p) = p.2 :=
  congrArg Prod.snd ((ha.packLow g).symm_apply_apply p)

end IsGE

lemma Arrow.side_rg {B : CxSh T} (u : A.Arrow B) (g : b + 1 = i) (x) :
    B.side g (u.rg.f i x) = (u.term b).d1 (A.side g x) := by
  change (B.term b).read1 (B.projCol _ 1 _ ((u.onCochains (.unit _ _)).f i x)) = _
  rw [Arrow.projCol_onCochains]
  exact (u.term b).read1_cell _

end AbcDConjecture.Transcendence.CxSh
