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
public import AbcDConjecture.Transcendence.Geo.Cx.Ops
public import AbcDConjecture.Transcendence.Geo.ModSh.PushTop
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.TopSite.LocalSlice
public import AbcDConjecture.Transcendence.Geo.TopSite.Total
public import AbcDConjecture.Transcendence.Geo.Topos.AbCohom
public import AbcDConjecture.Transcendence.Geo.Topos.AbExactOn
import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.ExactTool
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Push
public import AbcDConjecture.Transcendence.Geo.Topos.PushCx
public import AbcDConjecture.Transcendence.Geo.Topos.Rpush
public import AbcDConjecture.Transcendence.Geo.Topos.SkySplit
public import AbcDConjecture.Transcendence.Geo.Topos.Slice
public import AbcDConjecture.Transcendence.Geo.Topos.SliceBasic
import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic
public import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.SeparatedMap

/-!
# Direct-image and slice criteria for cohomology

The `IsPush` condition means that the arrow identifies its source with the termwise direct image.
The induced map on cohomology is bijective if there is a basis over whose preimages the target is
acyclic, or along a closed embedding. This applies also to sheaves of modules. On spaces the slice
condition is equivalent to a homeomorphism of the corresponding étalé spaces.

-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open TopologicalSpace Filter Topology Function

section General

variable {S T : Site}

namespace AbSh.Arrow

variable {A : AbSh S} {B : AbSh T} {u : A.Arrow B}

/-- An arrow identifies its source with direct image. -/
def IsPush (u : A.Arrow B) : Prop :=
  u.base.IsPush (a := B.sheets) (b := A.sheets) ⟨fun p => u.app p, u.map⟩

lemma isPush_iff_chart :
    u.IsPush ↔ ∀ U, Bijective (u.onSection (U := S.yon U)
      (V := u.base.overSh U) (.chart ((u.base.over U).id))) :=
  Geom.isPush_iff_sec

end AbSh.Arrow

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T} {u : A.Arrow B}

/-- An arrow identifies its source with termwise direct image. -/
def IsPush (u : A.Arrow B) : Prop :=
  ∀ i, (u.term i).IsPush

private lemma cong {u v : A.Arrow B} (e : u = v) (p : T.pt) : HEq (u.app p) (v.app p) := by
  cases e; rfl

lemma counit_adjoint_app (u : A.Arrow B) (p : T.pt) :
    ((u.base.counitCx B).app p).comp ((u.base.adjoint u rfl).app (u.base p)) = u.app p :=
  eq_of_heq (cong (u.base.counit_adjoint u rfl) p)

lemma isPush_iff_adjoint :
    u.IsPush ↔ ∀ i q, Bijective (((u.base.adjoint u rfl).app q).f i) := by
  refine forall_congr' fun i => ?_
  let a : (u.base.pullSheets (A.sheets i)).Hom (B.sheets i) :=
    ⟨fun p => (u.term i).app p, (u.term i).map⟩
  let b : (A.sheets i).Hom (u.base.pushSheets (B.sheets i)) :=
    ⟨fun q => ((u.base.adjoint u rfl).app q).f i, (u.base.adjoint u rfl).map i⟩
  have e : u.base.transpose a = b :=
    u.base.transpose_unique _ _ fun p x => Cx.Hom.congr_f (u.counit_adjoint_app p) x
  change (∀ q, Bijective (u.base.transpose a q)) ↔ _
  rw [e]

lemma IsPush.qiso_adjoint (h : u.IsPush) :
    (u.base.adjoint u rfl).Qiso :=
  fun q => Cx.Hom.qiso_of_bijective _ fun i => isPush_iff_adjoint.mp h i q

lemma IsPush.qiso_Radjoint (h : u.IsPush) (hp : (u.base.pushToR B).Qiso) :
    (u.base.Radjoint u rfl).Qiso :=
  hp.comp h.qiso_adjoint

end CxSh.Arrow

lemma AbSh.Arrow.IsPush.single {A : AbSh S} {B : AbSh T} {u : A.Arrow B}
    (h : u.IsPush) (n : ℤ) : (u.single n).IsPush := by
  intro i
  rw [isPush_iff_chart]
  intro U
  let k : Sh.Piece u.base (S.yon U) (u.base.overSh U) := .chart ((u.base.over U).id)
  change Bijective (((u.single n).onSection k).f i)
  apply ((A.singleSections_bijective (S.yon U) n i).of_comp_iff _).mp
  change Bijective ((((u.single n).onSection k).comp (A.singleSections _ n)).f i)
  rw [singleSections]
  have b : Bijective (u.onSection k) := isPush_iff_chart.mp h U
  exact (B.singleSections_bijective _ n i).comp
    ⟨Cx.single.map_f_injective n i _ b.1, Cx.single.map_f_surjective n i _ b.2⟩

variable {U : Sh S} {V : Sh T}

/-- Over any piece exhibiting the target sheet as inverse image of the
source sheet, derived counit induces a qiso on cochains. -/
lemma Geom.Rcounit_qiso_onCochains (f : Geom T S)
    {B : CxSh T} (hb : B.BoundedBelow)
    (k : Sh.Piece f U V) (hk : ∀ p, Bijective (k.app p)) :
    ((f.Rcounit B).onCochains k).Qiso := by
  apply (f.Rpush_intoCochains_qiso hb U).cancel_right
  rw [← CxSh.Arrow.intoCochains]
  apply (B.god_intoCochains_qiso hb V).comp
  apply Cx.Hom.qiso_of_bijective
  intro i
  exact (k.hom.precomp_bijective hk (B.god.sheets i)).comp
    (f.pushSection_bijective B.god U i)

namespace CxSh.Arrow

variable {A : CxSh S} {B : CxSh T}

lemma Radjoint_onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    ((u.base.Rcounit B).onCochains k).comp ((u.base.Radjoint u rfl).onCochains U) =
      (B.augment.onCochains V).comp (u.onCochains k) := by
  rw [← Hom.onCochains_arrow, ← Hom.onCochains_arrow, ← onCochains_comp, ← onCochains_comp]
  exact onCochains_congr (u.base.Rcounit_Radjoint u rfl) (fun _ _ _ => rfl)

lemma qiso_onCochains_of_Radjoint (u : A.Arrow B) (hb : B.BoundedBelow)
    (h : (u.base.Radjoint u rfl).Qiso)
    (k : Sh.Piece u.base U V) (hk : ∀ p, Bijective (k.app p)) :
    (u.onCochains k).Qiso := by
  apply ((B.augment_qiso hb).onCochains V).cancel_left
  rw [← Radjoint_onCochains]
  exact (u.base.Rcounit_qiso_onCochains hb k hk).comp (h.onCochains U)

lemma qisoRg_of_Radjoint (u : A.Arrow B) (hb : B.BoundedBelow)
    (h : (u.base.Radjoint u rfl).Qiso) : u.rg.Qiso :=
  u.qiso_onCochains_of_Radjoint hb h (.unit _ _) (fun _ => bijective_id)

lemma IsPush.qiso_onCochains {u : A.Arrow B} (h : u.IsPush)
    (hb : B.BoundedBelow) (hp : (u.base.pushToR B).Qiso)
    (k : Sh.Piece u.base U V) (hk : ∀ p, Bijective (k.app p)) :
    (u.onCochains k).Qiso :=
  u.qiso_onCochains_of_Radjoint hb (h.qiso_Radjoint hp) k hk

lemma IsPush.qiso_rg {u : A.Arrow B} (h : u.IsPush)
    (hb : B.BoundedBelow) (hp : (u.base.pushToR B).Qiso) : u.rg.Qiso :=
  u.qisoRg_of_Radjoint hb (h.qiso_Radjoint hp)

end CxSh.Arrow

namespace AbSh

/-- Acyclic for direct image: direct image computes derived direct image. -/
def AcyclicFor (B : AbSh T) (f : Geom T S) : Prop :=
  (f.pushToR (B.single 0)).Qiso

variable {A : AbSh S} {B : AbSh T} {u : A.Arrow B}

lemma Arrow.IsPush.bijective_H (h : u.IsPush) (hb : B.AcyclicFor u.base) (i : ℤ) :
    Bijective (u.H i) :=
  (h.single 0).qiso_rg (single.boundedBelow B 0) hb i

end AbSh

namespace ModSh

variable {R : RingSh S} {P : RingSh T} {f : Geom T S}
variable {φ : RingSh.Map f R P} {M : ModSh R} {N : ModSh P}
variable {u : Map φ M N}

abbrev AcyclicFor (N : ModSh P) (f : Geom T S) := N.ab.AcyclicFor f

lemma Map.IsPush.arrow (h : u.IsPush) : u.arrow.IsPush := h

lemma Map.IsPush.bijective_H (h : u.IsPush) (hn : N.AcyclicFor f) (i : ℤ) :
    Bijective (u.H i) :=
  h.arrow.bijective_H hn i

end ModSh

section

variable {U' : Sh S}

lemma CxSh.res_qiso (A : CxSh S) (k : U'.Hom U) (hk : ∀ p, Bijective (k.app p)) :
    (A.res k).Qiso :=
  (A.res k).qiso_of_bijective fun i => k.precomp_bijective hk (A.sheets i)

lemma AbSh.resH_bijective (A : AbSh S) (k : U'.Hom U) (hk : ∀ p, Bijective (k.app p)) (i : ℤ) :
    Bijective (A.resH k i) :=
  (A.single 0).god.res_qiso k hk i

lemma AbSh.acyclicOn_res_iff (A : AbSh S) (k : U'.Hom U) (hk : ∀ p, Bijective (k.app p)) :
    A.AcyclicOn U' ↔ A.AcyclicOn U := by
  constructor
  · intro h i hi; have := h i hi
    exact (A.resH_bijective k hk i).1.subsingleton
  · intro h i hi; have := h i hi
    exact (A.resH_bijective k hk i).2.subsingleton

end

end General

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Acyclicity over a topological space -/

/-- Piece from an inclusion into the preimage of an open. -/
def Geom.pieceLE (f : Geom (TopSite Y) (TopSite X))
    {U : Opens X} {V : Opens Y} (h : V ≤ f.invOpen U) :
    Sh.Piece f ((TopSite X).yon U) ((TopSite Y).yon V) :=
  .chart ⟨fun _ x => ⟨h x.down⟩, fun _ _ _ => TopSite.over_good ..⟩

lemma AbSh.acyclicOn_top_iff (A : AbSh (TopSite X)) :
    A.AcyclicOn ((TopSite X).yon (⊤ : Opens X)) ↔ A.Acyclic :=
  A.acyclicOn_res_iff (U' := (TopSite X).yon (⊤ : Opens X))
    ⟨fun _ _ => (), fun _ _ _ => Sheets.global_const _ () _⟩
    (fun _ => ⟨fun x y _ => by cases x; cases y; rfl, fun _ => ⟨⟨trivial⟩, rfl⟩⟩)

/-! ### Closed embeddings -/

variable {f : Geom (TopSite Y) (TopSite X)}
variable {B : CxSh (TopSite Y)} {B' : CxSh (TopSite Y)}
variable {A : CxSh (TopSite X)}

lemma Geom.counitCx_bijective (hf : IsInducing f) (y : Y) (i : ℤ) :
    Bijective (((f.counitCx B).app y).f i) :=
  Geom.counit_bijective hf (B.sheets i) y

lemma Geom.counitCx_qiso (hf : IsInducing f) : (f.counitCx B).Qiso :=
  fun y => Cx.Hom.qiso_of_bijective _ (Geom.counitCx_bijective hf y)

lemma Geom.subsingleton_pushCx (f : Geom (TopSite Y) (TopSite X))
    (B : CxSh (TopSite Y)) {x : X} (hx : x ∉ closure (Set.range f)) (i : ℤ) :
    Subsingleton (((f.pushCx B).stalk x).E i) :=
  f.subsingleton_push (B.sheets i) hx

lemma Geom.acyclic_pushCx (f : Geom (TopSite Y) (TopSite X))
    (B : CxSh (TopSite Y)) {x : X} (hx : x ∉ closure (Set.range f)) :
    ((f.pushCx B).stalk x).Acyclic := by
  intro i
  have := f.subsingleton_pushCx B hx i
  infer_instance

private lemma qiso_into_push_closed (hf : IsClosedEmbedding f)
    (u : A.Hom (f.pushCx B)) (h : ((f.counitCx B).comp u.arrow).Qiso)
    (ha : ∀ x ∉ Set.range f, (A.stalk x).Acyclic) : u.Qiso := by
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    exact (Geom.counitCx_qiso (B := B) hf.isInducing y).cancel_left (h y)
  · intro i
    have h₁ := ha x hx i
    have h₂ := f.acyclic_pushCx B (by rwa [hf.isClosed_range.closure_eq]) (x := x) i
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

lemma CxSh.Hom.Qiso.push_closed {u : B.Hom B'} (h : u.Qiso)
    (hf : IsClosedEmbedding f) : (u.push f).Qiso := by
  apply qiso_into_push_closed hf
  · rw [counit_push]
    exact fun y => (h y).comp (Geom.counitCx_qiso hf.isInducing y)
  · intro x hx
    exact f.acyclic_pushCx B (by rwa [hf.isClosed_range.closure_eq])

lemma Geom.qiso_pushToR_closed (hf : IsClosedEmbedding f) (hb : B.BoundedBelow) :
    (f.pushToR B).Qiso :=
  (B.augment_qiso hb).push_closed hf

lemma AbSh.acyclicFor_closed (M : AbSh (TopSite Y)) (hf : IsClosedEmbedding f) :
    M.AcyclicFor f :=
  Geom.qiso_pushToR_closed hf (single.boundedBelow M 0)

lemma ModSh.Map.IsPush.bijective_H_closed
    {R : RingSh (TopSite X)} {P : RingSh (TopSite Y)} {φ : RingSh.Map f R P}
    {M : ModSh R} {N : ModSh P} {u : Map φ M N} (h : u.IsPush)
    (hf : IsClosedEmbedding f) (i : ℤ) :
    Bijective (u.H i) :=
  h.bijective_H (N.ab.acyclicFor_closed hf) i

/-! ### Slice invariance on spaces -/

/-- Identify points of the étalé space with total points of a sheaf. -/
def Sh.etaleTotalEquiv (U : Sh (TopSite X)) : U.sheets.Total ≃ U.Total where
  toFun z := ⟨z.base, z.fiber⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Sh.Piece

variable {U : Sh (TopSite X)} {V : Sh (TopSite Y)}

/-- `total` as a map of étalé spaces. -/
def etaleMap (k : Piece f U V) (z : V.sheets.Total) : U.sheets.Total :=
  ⟨f z.base, k.app _ z.fiber⟩

lemma continuous_etaleMap (k : Piece f U V) : Continuous k.etaleMap := by
  obtain ⟨g, rfl⟩ := TopSite.map_bijective.surjective f
  exact Sheets.Total.continuous_iff.mpr fun _ s =>
    (Sheets.good_pull_iff_continuous g).mp (k.hom.map s.good)

lemma bijective_etaleMap_iff (k : Piece f U V) :
    Bijective k.etaleMap ↔ Bijective k.total := by
  rw [← U.etaleTotalEquiv.bijective.of_comp_iff']
  exact V.etaleTotalEquiv.bijective.of_comp_iff k.total

lemma isHomeomorph_etaleMap (k : Piece f U V)
    (hf : IsLocalHomeomorph f) (hk : Bijective k.total) :
    IsHomeomorph k.etaleMap := by
  have h : IsLocalHomeomorph k.etaleMap :=
    (show IsLocalHomeomorph (Sheets.Total.base ∘ k.etaleMap)
      from hf.comp (Sheets.Total.isLocalHomeomorph_base V.sheets)).of_comp
      (Sheets.Total.isLocalHomeomorph_base U.sheets) k.continuous_etaleMap
  exact ⟨k.continuous_etaleMap, h.isOpenMap, k.bijective_etaleMap_iff.mpr hk⟩

private lemma chart_ext {P : Opens X} (z z' : ((TopSite X).yon P).Total) (e : z.1 = z'.1) :
    z = z' := by
  obtain ⟨x, ⟨_⟩⟩ := z
  obtain ⟨y, ⟨_⟩⟩ := z'
  obtain rfl : x = y := e
  rfl

lemma chart_bijective {P : Opens X} {Q : Opens Y}
    (k : Piece f ((TopSite X).yon P) ((TopSite Y).yon Q)) (hk : Set.BijOn f Q P) :
    Bijective k.total := by
  constructor
  · intro z z' e
    exact chart_ext _ _ (hk.injOn z.2.down z'.2.down (congrArg Sigma.fst e))
  · intro z
    obtain ⟨y, hy, e⟩ := hk.surjOn z.2.down
    exact ⟨⟨y, ⟨hy⟩⟩, chart_ext _ _ e⟩

lemma isSlice_of_homeo {k : Piece f U V} (hk : IsHomeomorph k.etaleMap) :
    k.IsSlice where
  bijective := k.bijective_etaleMap_iff.mp hk.bijective
  refine := by
    intro (P : Opens X) l (Q : Opens Y) m a e y hy
    let s : V.sheets.Sec Q := m
    -- The composite Q → V → U is open embedding. Moreover,
    -- its image lies on the graph of l.
    have ho : IsOpen (f.pt '' Q) := by
      have h := ((Sheets.Total.isOpenMap_base U.sheets).comp hk.isOpenMap)
        _ s.good.isOpen_range_graph
      rw [← Set.range_comp] at h
      change IsOpen (Set.range (f.pt ∘ (Subtype.val : Q → Y))) at h
      rwa [Set.range_comp, Subtype.range_val] at h
    let b (x : Q) : ((TopSite X).yon P).Total := ⟨f x, a.app x ⟨x.property⟩⟩
    let t (z : ((TopSite X).yon P).Total) : U.sheets.Total := ⟨z.1, l _ z.2⟩
    have et (x : Q) : k.etaleMap (V.sheets.graph s x) = t (b x) :=
      congrArg (Sheets.Total.mk _) (e x _)
    have hi : Set.InjOn f Q := by
      intro x hx z hz h
      have h' : V.sheets.graph s ⟨x, hx⟩ = V.sheets.graph s ⟨z, hz⟩ := by
        apply hk.bijective.1
        rw [et, et]
        exact congrArg t (chart_ext _ _ h)
      exact congrArg Sheets.Total.base h'
    let D : Opens X := ⟨_, ho⟩
    have hd : D ≤ P := by
      rintro _ ⟨x, hx, rfl⟩
      exact (a.app x ⟨hx⟩).down
    have hq : Q ≤ f.invOpen D := fun _ hx => ⟨_, hx, rfl⟩
    refine ⟨D, Q, (TopSite X).yonMap hd.hom, Sheets.id _, f.pieceLE hq, hy,
      chart_bijective _ hi.bijOn_image, rfl, ?_⟩
    intro q z
    rfl

lemma isSlice_of_local (k : Piece f U V)
    (hf : IsLocalHomeomorph f) (hk : Bijective k.total) :
    k.IsSlice :=
  isSlice_of_homeo (k.isHomeomorph_etaleMap hf hk)

end Sh.Piece

/-! ### Restricting to opens -/

namespace Geom

variable (f : Geom (TopSite Y) (TopSite X))

/-- Piece from global to an open. -/
def pieceOpen {U : Opens X} (h : ∀ y, f y ∈ U) :
    Sh.Piece f ((TopSite X).yon U) (Sh.const (TopSite Y) Unit) :=
  .chart ⟨fun y _ => ⟨h y⟩, fun _ _ _ => TopSite.over_good ..⟩

lemma isSlice_pieceOpen {U : Opens X} (h : ∀ y, f y ∈ U)
    (hf : IsOpenEmbedding f) (hs : (U : Set X) ⊆ Set.range f) :
    (f.pieceOpen h).IsSlice := by
  refine Sh.Piece.isSlice_of_local _ hf.isLocalHomeomorph ⟨?_,?_⟩
  · rintro ⟨y, ⟨⟩⟩ ⟨z, ⟨⟩⟩ e
    obtain rfl : y = z := hf.injective (congrArg Sigma.fst e)
    rfl
  · rintro ⟨x, ⟨hx⟩⟩
    obtain ⟨y, rfl⟩ := hs hx
    exact ⟨⟨y, ()⟩, rfl⟩

end Geom

namespace AbSh.Arrow

section
variable {S T : Site}
variable {M : AbSh S} {N : AbSh T}
variable {U : Sh S} {V : Sh T}

lemma bijective_HOn_of_slice (u : M.Arrow N) {k : Sh.Piece u.base U V}
    (hk : k.IsSlice) (h : ∀ p, V p → Bijective (u.app p)) (i : ℤ) :
    Bijective (u.HOn k i) :=
  (u.single 0).qiso_onCochains_of_slice hk (fun p x =>
    Cx.Hom.qiso_of_bijective _ fun _ =>
    ⟨Cx.single.map_f_injective _ _ _ (h p x).1, Cx.single.map_f_surjective _ _ _ (h p x).2⟩) i

lemma acyclicOn_iff_of_slice (u : M.Arrow N) {k : Sh.Piece u.base U V}
    (hk : k.IsSlice) (h : ∀ p, V p → Bijective (u.app p)) :
    M.AcyclicOn U ↔ N.AcyclicOn V := by
  constructor
  · intro hm i hi; have := hm i hi
    exact (u.bijective_HOn_of_slice hk h i).2.subsingleton
  · intro hn i hi; have := hn i hi
    exact (u.bijective_HOn_of_slice hk h i).1.subsingleton

end

variable {M : AbSh (TopSite X)} {N : AbSh (TopSite Y)}
variable {U : Opens X}

lemma acyclicOn_iff_open (u : M.Arrow N)
    (hf : IsOpenEmbedding u.base) (hs : Set.range u.base = (U : Set X))
    (hu : ∀ y, Bijective (u.app y)) :
    M.AcyclicOn ((TopSite X).yon U) ↔ N.Acyclic :=
  u.acyclicOn_iff_of_slice
    (u.base.isSlice_pieceOpen (fun y => hs.le (Set.mem_range_self y)) hf hs.ge)
    (fun p _ => hu p)

end AbSh.Arrow

lemma ModSh.Map.acyclicOn_iff_open {R : RingSh (TopSite X)} {P : RingSh (TopSite Y)}
    {φ : RingSh.Map f R P} {M : ModSh R} {N : ModSh P} {U : Opens X}
    (u : Map φ M N) (hf : IsOpenEmbedding f) (hs : Set.range f = (U : Set X))
    (hu : ∀ y, Bijective (u y)) :
    M.AcyclicOn ((TopSite X).yon U) ↔ N.Acyclic :=
  u.arrow.acyclicOn_iff_open hf hs hu

end Top
end AbcDConjecture.Transcendence
