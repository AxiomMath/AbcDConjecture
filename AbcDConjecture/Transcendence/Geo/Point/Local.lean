/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Sheaves.Stalks

/-! # Points valued in a local ring

A point `Scheme.pt X A` over a local ring `A` evaluates raw functions on `X` by passing through
the stalk at its support.

`x.support` (for `x : Scheme.pt X A` with A local) is the image of the closed point,
i.e., the point in the underlying space of X that we picture as
"where x lives". We can evaluate there in multiple ways:

* `x.eval` evaluates raw functions
* `x.evalOs`, `x.evalOs'` are for evaluation on the stalk itself
* `Scheme.ptOs X y` is the tautological local point at y with values in the stalk

Support and evaluation on all raw functions are natural with respect to
local maps of local rings. Evaluation of regular functions is natural
with respect to arbitrary maps of local rings.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry

open AbcDConjecture.AlgebraicGeometry.Scheme (Raw RegAt RegOn exists_regAt rawOf rawOf_apply)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (stalkMapAt rawMap rawMap_apply comp_rawMap)

universe u
variable {X Y Z : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme

open _root_.AlgebraicGeometry.Scheme (fromSpecStalk_closedPoint stalkClosedPointTo
  isLocalHom_stalkClosedPointTo' Spec_stalkClosedPointTo_fromSpecStalk
  SpecMap_stalkMap_fromSpecStalk)

lemma Hom.pt_injective (f : X ⟶ Y) [Mono f] :
    Function.Injective (Scheme.Hom.pt f : Scheme.pt X A → _) :=
  fun _ _ h ↦ pt.ext <| (cancel_mono f).mp (congrArg pt.hom h)

/-- The tautological local point at y, valued in its stalk. -/
def ptOs (X : Scheme.{u}) (y : X) : Scheme.pt X (X.presheaf.stalk y) := ⟨X.fromSpecStalk y⟩

instance (y : X) : Mono (Scheme.ptOs X y).hom :=
  inferInstanceAs (Mono (X.fromSpecStalk y))

lemma ptOs_map_injective (y : X) :
    Function.Injective ((Scheme.ptOs X y).map : (X.presheaf.stalk y →+* A) → _) := by
  intro f g h
  have : Sp.map f = Sp.map g := (cancel_mono (Scheme.ptOs X y).hom).mp (congrArg pt.hom h)
  simpa only [Sp.pre_map] using congrArg Sp.pre this

lemma pt_ptOs (f : X ⟶ Y) (x : X) :
    Scheme.Hom.pt f (Scheme.ptOs X x) = (Scheme.ptOs Y (f x)).map ((f.stalkMap x).hom) :=
  pt.ext (SpecMap_stalkMap_fromSpecStalk f).symm

namespace pt

variable [IsLocalRing A] [IsLocalRing B]

/-- Support of a point valued in a local ring. -/
def support (x : Scheme.pt X A) : X := x.hom (IsLocalRing.closedPoint A)

@[simp] lemma support_pt (f : X ⟶ Y) (x : Scheme.pt X A) :
    (Scheme.Hom.pt f x).support = f x.support := rfl

@[simp] lemma support_ptOs (y : X) : (Scheme.ptOs X y).support = y :=
  fromSpecStalk_closedPoint

lemma support_map (x : Scheme.pt X A) (f : A →+* B) [IsLocalHom f] :
    (x.map f).support = x.support :=
  congrArg x.hom (Spec_closedPoint (f := CommRingCat.ofHom f))

lemma specializes_support (x : Scheme.pt X A) (i : Sp A) :
    x.hom i ⤳ x.support :=
  (IsLocalRing.specializes_closedPoint i).map x.hom.continuous

lemma specializes_support_map (x : Scheme.pt X A) (f : A →+* B) :
    (x.map f).support ⤳ x.support :=
  x.specializes_support _

/-- Evaluation on the stalk. -/
def evalOs (x : Scheme.pt X A) : X.presheaf.stalk x.support →+* A :=
  (stalkClosedPointTo x.hom).hom

instance (x : Scheme.pt X A) : IsLocalHom x.evalOs :=
  isLocalHom_stalkClosedPointTo' x.hom

/-- Evaluation of a raw function through the stalk at a specified point. -/
def evalOs' (x : Scheme.pt X A) (y : X) (h : x.support = y) : X.presheaf.stalk y →+* A :=
  h ▸ x.evalOs

instance (x : Scheme.pt X A) (y : X) (h : x.support = y) : IsLocalHom (x.evalOs' y h) := by
  subst y
  exact inferInstanceAs (IsLocalHom x.evalOs)

@[simp] lemma ptOs_map_evalOs (x : Scheme.pt X A) :
    (Scheme.ptOs X x.support).map x.evalOs = x :=
  pt.ext (Spec_stalkClosedPointTo_fromSpecStalk x.hom)

@[simp] lemma ptOs_map_evalOs' (x : Scheme.pt X A) (y : X) (h : x.support = y) :
    (Scheme.ptOs X y).map (x.evalOs' y h) = x := by
  subst y
  exact ptOs_map_evalOs x

lemma eq_of_evalOs' (x x' : Scheme.pt X A) (y : X) (h : x.support = y) (h' : x'.support = y)
    (e : x.evalOs' y h = x'.evalOs' y h') : x = x' := by
  exact (x.ptOs_map_evalOs' y h).symm.trans ((congrArg _ e).trans (x'.ptOs_map_evalOs' y h'))

@[simp] lemma evalOs'_ptOs_map (y : X) (f : X.presheaf.stalk y →+* A)
    (h : ((Scheme.ptOs X y).map f).support = y) :
    ((Scheme.ptOs X y).map f).evalOs' y h = f :=
  ptOs_map_injective y (ptOs_map_evalOs' _ _ h)

@[simp] lemma evalOs'_ptOs (y : X) :
    (Scheme.ptOs X y).evalOs' y (support_ptOs _) = RingHom.id _ :=
  ptOs_map_injective y ((ptOs_map_evalOs' ..).trans (map_id _).symm)

lemma evalOs'_pt (f : X ⟶ Y) (x : Scheme.pt X A) (y : X) (z : Y)
    (h : x.support = y) (k : f y = z) :
    (Scheme.Hom.pt f x).evalOs' z ((congrArg f h).trans k) =
      (x.evalOs' y h).comp (stalkMapAt f y z k) := by
  subst y z
  change (Scheme.Hom.pt f x).evalOs = x.evalOs.comp ((f.stalkMap x.support).hom)
  apply ptOs_map_injective
  calc
    _ = Scheme.Hom.pt f x := ptOs_map_evalOs _
    _ = Scheme.Hom.pt f ((Scheme.ptOs X x.support).map x.evalOs) :=
      congrArg (Scheme.Hom.pt f) (ptOs_map_evalOs x).symm
    _ = (Scheme.Hom.pt f (Scheme.ptOs X x.support)).map x.evalOs := pt_map _ _ _
    _ = ((Scheme.ptOs Y (f x.support)).map ((f.stalkMap x.support).hom)).map x.evalOs :=
      congrArg (fun a => a.map x.evalOs) (pt_ptOs f x.support)
    _ = _ := map_map _ _ _

lemma evalOs_pt (f : X ⟶ Y) (x : Scheme.pt X A) :
    (Scheme.Hom.pt f x).evalOs = x.evalOs.comp ((f.stalkMap x.support).hom) :=
  evalOs'_pt f x _ _ rfl rfl

lemma evalOs'_map (x : Scheme.pt X A) (f : A →+* B) (y : X)
    (h : x.support = y) (k : (x.map f).support = y) :
    (x.map f).evalOs' y k = f.comp (x.evalOs' y h) := by
  apply ptOs_map_injective
  rw [ptOs_map_evalOs', ← map_map, ptOs_map_evalOs']

/-- Evaluation of raw functions. -/
def eval (x : Scheme.pt X A) : Raw X →+* A :=
  x.evalOs.comp (Pi.evalRingHom (fun y ↦ X.presheaf.stalk y) x.support)

lemma eval_def (x : Scheme.pt X A) (s : Raw X) :
    x.eval s = x.evalOs (s x.support) := rfl

lemma eval_def' (x : Scheme.pt X A) (y : X) (h : x.support = y) (s : Raw X) :
    x.eval s = x.evalOs' y h (s y) := by
  subst y
  rfl

lemma eval_congr (x : Scheme.pt X A) {s t : Raw X} (h : s x.support = t x.support) :
    x.eval s = x.eval t :=
  congrArg x.evalOs h

lemma eval_pt (f : X ⟶ Y) (x : Scheme.pt X A) (s : Raw Y) :
    (Scheme.Hom.pt f x).eval s = x.eval (rawMap f s) := by
  rw [eval_def' (Scheme.Hom.pt f x) (f x.support) rfl, evalOs'_pt f x _ _ rfl rfl]
  rfl

lemma eval_map_of_support_eq (x : Scheme.pt X A) (f : A →+* B) (s : Raw X)
    (k : (x.map f).support = x.support) :
    (x.map f).eval s = f (x.eval s) := by
  rw [eval_def' _ _ k, x.evalOs'_map f _ rfl]
  rfl

lemma eval_map (x : Scheme.pt X A) (f : A →+* B) [IsLocalHom f] (s : Raw X) :
    (x.map f).eval s = f (x.eval s) :=
  x.eval_map_of_support_eq f s (x.support_map f)

@[simp] lemma eval_ptOs (y : X) (s : Raw X) : (Scheme.ptOs X y).eval s = s y := by
  rw [eval_def' _ _ (support_ptOs y), evalOs'_ptOs, RingHom.id_apply]

lemma eq_of_eval_reg (x x' : Scheme.pt X A) (h : x.support = x'.support)
    (e : ∀ s : Raw X, RegAt X x.support s → x.eval s = x'.eval s) : x = x' := by
  apply eq_of_evalOs' _ _ _ rfl h.symm
  apply RingHom.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := exists_regAt X a
  simpa only [x.eval_def' _ rfl, x'.eval_def' _ h.symm] using e s hs

lemma eq_of_eval (x x' : Scheme.pt X A) (h : x.support = x'.support)
    (e : ∀ s : Raw X, x.eval s = x'.eval s) : x = x' :=
  eq_of_eval_reg x x' h (fun s _ => e s)

/-- Lift along an open immersion. -/
def lift (x : Scheme.pt X A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Scheme.pt Y A :=
  ⟨IsOpenImmersion.lift f x.hom (by
    rintro _ ⟨i, rfl⟩
    exact (x.specializes_support i).mem_open f.isOpenEmbedding.isOpen_range h)⟩

@[simp] lemma pt_lift (x : Scheme.pt X A) (f : Y ⟶ X) [IsOpenImmersion f]
    (h : x.support ∈ Set.range f) : Scheme.Hom.pt f (x.lift f h) = x :=
  pt.ext (IsOpenImmersion.lift_fac ..)

lemma mem_range_pt_iff (f : Y ⟶ X) [IsOpenImmersion f] (x : Scheme.pt X A) :
    x ∈ Set.range (Scheme.Hom.pt f) ↔ x.support ∈ Set.range f := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.support, rfl⟩
  · exact fun h => ⟨_, x.pt_lift f h⟩

/-- Restrict a local point to an open containing its support. -/
def restrict (x : Scheme.pt X A) (U : X.Opens) (h : x.support ∈ U) : Scheme.pt U.toScheme A :=
  x.lift U.ι (by rwa [U.range_ι])

@[simp] lemma pt_restrict (x : Scheme.pt X A) (U : X.Opens) (h : x.support ∈ U) :
    Scheme.Hom.pt U.ι (x.restrict U h) = x :=
  x.pt_lift _ _

end pt

lemma Hom.ext_ptOs (f g : X ⟶ Y)
    (h : ∀ x : X, Scheme.Hom.pt f (Scheme.ptOs X x) = Scheme.Hom.pt g (Scheme.ptOs X x)) :
    f = g := by
  have hb (x : X) : f x = g x := by
    simpa using congrArg Scheme.pt.support (h x)
  refine _root_.AlgebraicGeometry.Scheme.Hom.ext (by ext x; exact hb x) fun U ↦ ?_
  ext s
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  rw [ConcreteCategory.comp_apply]
  have inc : g ⁻¹ᵁ U ≤ f ⁻¹ᵁ U := fun x hx => show f x ∈ U from (hb x).symm ▸ hx
  change X.presheaf.germ (g ⁻¹ᵁ U) x hx (X.presheaf.map (homOfLE inc).op (f.app U s)) =
    X.presheaf.germ (g ⁻¹ᵁ U) x hx (g.app U s)
  rw [X.presheaf.germ_res_apply]
  change g x ∈ U at hx
  have h' : f x ∈ U := (hb x).symm ▸ hx
  have H := congrArg (fun p ↦ p.eval (rawOf Y U s)) (h x)
  simp only [pt.eval_pt, pt.eval_ptOs, rawMap_apply, rawOf_apply Y s h',
    rawOf_apply Y s hx] at H
  exact ((f.germ_stalkMap_apply U x h' s).symm.trans H).trans (g.germ_stalkMap_apply U x hx s)

lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : Scheme.pt X A),
      Scheme.Hom.pt f x = Scheme.Hom.pt g x) : f = g :=
  Scheme.Hom.ext_ptOs f g (fun _ ↦ h _)

lemma Hom.ext_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (x : Scheme.pt X A),
      Scheme.Hom.pt f x = Scheme.Hom.pt g x) : f = g :=
  Scheme.Hom.ext_local_pt f g h

end Scheme

/-! ## Raw coordinates for spectra -/

namespace Sp

/-- Raw function on affine space defined by an element of its ring. -/
def raw : R →+* Raw (Sp R) :=
  RingHom.pi fun x => (Scheme.ptOs (Sp R) x).toRingHom

lemma raw_apply (r : R) (x : Sp R) :
    raw r x = (Scheme.ptOs (Sp R) x).toRingHom r := rfl

/-- Global section defined by an element of R, via ΓSpecIso. -/
def global : R ≃+* Γ(Sp R, ⊤) :=
  (_root_.AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

lemma raw_eq_germ (r : R) (x : Sp R) :
    raw r x = (Sp R).presheaf.germ ⊤ x trivial (global r) := by
  let φ := ((Sp R).presheaf.germ ⊤ x trivial).hom.comp global.toRingHom
  have h : Scheme.ptOs (Sp R) x = pt φ :=
    Scheme.pt.ext (Spec.fromSpecStalk_eq _ x)
  rw [raw_apply, h, toRingHom_pt]
  rfl

lemma raw_injective : Function.Injective (raw : R → _) := by
  intro r s h
  apply global.injective
  apply TopCat.Presheaf.section_ext (Sp R).sheaf
  intro x _
  exact (raw_eq_germ r x).symm.trans ((congrFun h x).trans (raw_eq_germ s x))

lemma exists_raw (s : Raw (Sp R)) (hs : RegOn (Sp R) Set.univ s) :
    ∃ r, raw r = s := by
  obtain ⟨t, ht⟩ := RegOn.exists_section (U := ⊤) hs
  obtain ⟨r, rfl⟩ := global.surjective t
  exact ⟨r, funext fun x => (raw_eq_germ r x).trans (ht x trivial)⟩

lemma regAt_raw (r : R) (x : Sp R) : RegAt (Sp R) x (raw r) :=
  ⟨⊤, trivial, global r, fun y _ => raw_eq_germ r y⟩

@[simp] lemma eval_raw [IsLocalRing A] (x : Scheme.pt (Sp R) A) (r : R) :
    x.eval (raw r) = x.toRingHom r := by
  symm
  calc
    _ = ((Scheme.ptOs (Sp R) x.support).map x.evalOs).toRingHom r := by rw [x.ptOs_map_evalOs]
    _ = _ := by rw [toRingHom_map]; rfl

end Sp

namespace Scheme.Hom

/-- Pull back elements of the affine coordinate ring as raw functions. -/
def spCoord (f : X ⟶ Sp R) : R →+* Raw X :=
  (rawMap f).comp Sp.raw

lemma spCoord_def (f : X ⟶ Sp R) (r : R) :
    Scheme.Hom.spCoord f r = rawMap f (Sp.raw r) := rfl

lemma regAt_spCoord (f : X ⟶ Sp R) (r : R) (x : X) : RegAt X x (Scheme.Hom.spCoord f r) :=
  (Sp.regAt_raw r (f x)).map f x

@[simp] lemma eval_spCoord [IsLocalRing A] (f : X ⟶ Sp R) (r : R) (x : Scheme.pt X A) :
    x.eval (Scheme.Hom.spCoord f r) = (Scheme.Hom.pt f x).toRingHom r :=
  (pt.eval_pt f x _).symm.trans (Sp.eval_raw _ r)

lemma spCoord_apply (f : X ⟶ Sp R) (r : R) (x : X) :
    Scheme.Hom.spCoord f r x = (Scheme.Hom.pt f (Scheme.ptOs X x)).toRingHom r :=
  (pt.eval_ptOs _ _).symm.trans (eval_spCoord ..)

lemma comp_spCoord (f : X ⟶ Y) (g : Y ⟶ Sp R) (r : R) :
    Scheme.Hom.spCoord (f ≫ g) r = rawMap f (Scheme.Hom.spCoord g r) := by
  rw [spCoord_def, comp_rawMap]; rfl

lemma spCoord_comp_map (f : X ⟶ Sp R) (g : A →+* R) (a : A) :
    Scheme.Hom.spCoord (f ≫ Sp.map g) a = Scheme.Hom.spCoord f (g a) := by
  funext x
  rw [spCoord_apply, spCoord_apply, pt.pt_comp, Sp.map_pt, Sp.toRingHom_pt,
    RingHom.comp_apply]

lemma spCoord_toSpecΓ (s : Γ(X, ⊤)) (x : X) :
    Scheme.Hom.spCoord X.toSpecΓ s x = X.presheaf.germ ⊤ x trivial s := by
  have h : Scheme.Hom.pt X.toSpecΓ (Scheme.ptOs X x) = Sp.pt (X.presheaf.germ ⊤ x trivial).hom :=
    Scheme.pt.ext (X.fromSpecStalk_toSpecΓ x)
  rw [spCoord_apply, h, Sp.toRingHom_pt]

lemma exists_spCoord (r : R →+* Raw X) (h : ∀ a, RegOn X Set.univ (r a)) :
    ∃ f : X ⟶ Sp R, (Scheme.Hom.spCoord f) = r := by
  have h' (a : R) : ∃ s, Scheme.Hom.spCoord X.toSpecΓ s = r a := by
    obtain ⟨s, hs⟩ := RegOn.exists_section (U := ⊤) (h a)
    exact ⟨s, funext fun x => (spCoord_toSpecΓ s x).trans (hs x trivial)⟩
  have hi : Function.Injective (Scheme.Hom.spCoord X.toSpecΓ) := by
    intro s t e
    apply TopCat.Presheaf.section_ext X.sheaf
    intro x _
    exact (spCoord_toSpecΓ s x).symm.trans ((congrFun e x).trans (spCoord_toSpecΓ t x))
  choose s hs using h'
  let g : R →+* Γ(X, ⊤) :=
    { toFun := s
      map_zero' := hi (by simp only [hs, map_zero])
      map_add' := fun a b => hi (by simp only [map_add, hs])
      map_one' := hi (by simp only [hs, map_one])
      map_mul' := fun a b => hi (by simp only [map_mul, hs]) }
  exact ⟨X.toSpecΓ ≫ Sp.map g,
    RingHom.ext fun a => (spCoord_comp_map _ _ a).trans (hs a)⟩

/-- Recover a morphism to an affine scheme from globally regular raw coordinates. -/
def ofSpCoord (r : R →+* Raw X) (h : ∀ a, RegOn X Set.univ (r a)) : X ⟶ Sp R :=
  (exists_spCoord r h).choose

@[simp] lemma spCoord_ofSpCoord (r : R →+* Raw X)
    (h : ∀ a, RegOn X Set.univ (r a)) : spCoord (ofSpCoord r h) = r :=
  (exists_spCoord r h).choose_spec

end Scheme.Hom

namespace Scheme.pt

lemma pt_hom (x : Scheme.pt X A) (f : A →+* B) : Scheme.Hom.pt x.hom (Sp.pt f) = x.map f := rfl

lemma pt_hom_id (x : Scheme.pt X A) : Scheme.Hom.pt x.hom (Sp.pt (RingHom.id A)) = x :=
  x.map_id

variable [IsLocalRing A] [IsLocalRing B]

lemma eval_map_of_reg (x : Scheme.pt X A) (f : A →+* B)
    (s : Raw X) (hs : RegAt X x.support s) :
    (x.map f).eval s = f (x.eval s) := by
  have hs' : RegOn (Sp A) Set.univ (rawMap x.hom s) := by
    obtain ⟨U, hU, h⟩ := hs.exists_regOn
    exact fun i _ => (h _ ((x.specializes_support i).mem_open U.isOpen hU)).map x.hom i
  obtain ⟨a, ha⟩ := Sp.exists_raw _ hs'
  have hx : x.eval s = a := calc
    _ = (Scheme.Hom.pt x.hom (Sp.pt (RingHom.id A))).eval s := by rw [pt_hom_id]
    _ = _ := by rw [eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]; rfl
  rw [hx, ← pt_hom, eval_pt, ← ha, Sp.eval_raw, Sp.toRingHom_pt]

end Scheme.pt

end AbcDConjecture.AlgebraicGeometry
