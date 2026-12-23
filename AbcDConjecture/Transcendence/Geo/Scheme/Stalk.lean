/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Pointwise regular functions on schemes

A `Raw X` is a family of elements of the structure sheaf stalks, indexed by all points of `X`.
`RegAt X x s` means that on some neighborhood of `x` the family is given by the germs of a
single section. `RegOn X U s` imposes this condition at every point of a subset `U`.
On an open set, `RegOn.sectionOf` recovers a section from such a family by sheaf gluing.

`rawOf` extends the germs of a section by zero outside its domain. Pullback of raw functions along
a scheme morphism preserves regularity.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry CategoryTheory Filter Topology

universe u

variable (X : _root_.AlgebraicGeometry.Scheme.{u})

/-- A raw function assigns to each point an element of its structure sheaf stalk. -/
abbrev Raw : Type u := (x : X) → (X.presheaf.stalk x : Type u)

/-- A raw function is regular at a point if it agrees locally with the germs of a section. -/
def RegAt (x : X) (s : Raw X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (t : Γ(X, U)), ∀ y hy, s y = X.presheaf.germ U y hy t

/-- A raw function is regular on a subset if it is regular at each of its points. -/
def RegOn (U : Set X) (s : Raw X) : Prop :=
  ∀ x ∈ U, RegAt X x s

open Classical in
/-- The raw function of a section, given by its germs on its domain and zero elsewhere. -/
def rawOf (U : X.Opens) (t : Γ(X, U)) : Raw X :=
  fun x ↦ if h : x ∈ U then X.presheaf.germ U x h t else 0

variable {X} {Y Z : _root_.AlgebraicGeometry.Scheme.{u}}

namespace Hom

variable (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The stalk ring map of `f` with its source stalk indexed by a specified image point. -/
def stalkMapAt (x : X) (y : Y) (h : f x = y) : Y.presheaf.stalk y →+* X.presheaf.stalk x :=
  h ▸ (f.stalkMap x).hom

instance (x : X) (y : Y) (h : f x = y) : IsLocalHom (stalkMapAt f x y h) := by
  subst y
  exact inferInstanceAs (IsLocalHom (f.stalkMap x).hom)

/-- At the given image point, `stalkMapAt` is the ordinary stalk ring map. -/
@[simp] lemma stalkMapAt_rfl (x : X) : stalkMapAt f x (f x) rfl = (f.stalkMap x).hom := rfl

/-- The stalk ring map of an identity at its image point is the identity. -/
lemma id_stalkMapAt (x : X) : stalkMapAt (𝟙 X) x x rfl = RingHom.id (X.presheaf.stalk x) :=
  CommRingCat.hom_ext_iff.mp (_root_.AlgebraicGeometry.Scheme.Hom.stalkMap_id X x)

/-- Point-specified stalk ring maps compose contravariantly. -/
lemma comp_stalkMapAt (x : X) (y : Y) (z : Z) (h : f x = y) (i : g y = z) :
    stalkMapAt (f ≫ g) x z ((congrArg g h).trans i) =
      (stalkMapAt f x y h).comp (stalkMapAt g y z i) := by
  subst y z
  exact CommRingCat.hom_ext_iff.mp (f.stalkMap_comp g x)

/-- Pull back a raw function by applying the stalk map at each point. -/
def rawMap : Raw Y →+* Raw X where
  toFun s x := (f.stalkMap x).hom (s (f x))
  map_zero' := funext fun x ↦ map_zero (f.stalkMap x).hom
  map_add' s t := funext fun x ↦ map_add (f.stalkMap x).hom (s (f x)) (t (f x))
  map_one' := funext fun x ↦ map_one (f.stalkMap x).hom
  map_mul' s t := funext fun x ↦ map_mul (f.stalkMap x).hom (s (f x)) (t (f x))

/-- Pointwise formula for pullback of a raw function. -/
lemma rawMap_apply (s : Raw Y) (x : X) :
    rawMap f s x = (f.stalkMap x).hom (s (f x)) := rfl

/-- The identity morphism acts as the identity on raw functions. -/
@[simp] lemma id_rawMap (X : _root_.AlgebraicGeometry.Scheme.{u}) :
    rawMap (𝟙 X) = RingHom.id (Raw X) := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (id_stalkMapAt x) (s x)

/-- Raw function pullback reverses composition of scheme morphisms. -/
@[simp] lemma comp_rawMap : rawMap (f ≫ g) = (rawMap f).comp (rawMap g) := by
  apply RingHom.ext
  intro s
  funext x
  exact DFunLike.congr_fun (comp_stalkMapAt f g x (f x) (g (f x)) rfl rfl) (s (g (f x)))

end Hom

variable (X)

/-- On the domain of a section, its associated raw function is given by the section's germs. -/
lemma rawOf_apply {U : X.Opens} (t : Γ(X, U)) {x : X} (hx : x ∈ U) :
    rawOf X U t x = X.presheaf.germ U x hx t := dite_eq_left hx

/-- The raw function of a section is regular on the section's domain. -/
lemma regOn_rawOf (U : X.Opens) (t : Γ(X, U)) : RegOn X U (rawOf X U t) :=
  fun _ hx ↦ ⟨U, hx, t, fun _ hy ↦ rawOf_apply X t hy⟩

/-- Every stalk element is the value of a raw function regular at that point. -/
lemma exists_regAt {x : X} (a : X.presheaf.stalk x) : ∃ s : Raw X, RegAt X x s ∧ s x = a := by
  obtain ⟨U, hx, t, rfl⟩ := X.presheaf.exists_germ_eq a
  exact ⟨_, regOn_rawOf X U t x hx, rawOf_apply X t hx⟩

variable {X} {x : X} {s t : Raw X}

/-- Regularity at a point implies regularity at all sufficiently nearby points. -/
lemma RegAt.eventually (h : RegAt X x s) : ∀ᶠ y in 𝓝 x, RegAt X y s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact mem_of_superset (U.isOpen.mem_nhds hx) fun _ hy ↦ ⟨U, hy, a, ha⟩

/-- The local section witnessing regularity may be restricted to satisfy a neighborhood property. -/
lemma RegAt.exists_mem (h : RegAt X x s) {P : X → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : ∀ y ∈ U, P y) (a : Γ(X, U)),
      ∀ y hy, s y = X.presheaf.germ U y hy a := by
  obtain ⟨V, hx, a, ha⟩ := h
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp (inter_mem (V.isOpen.mem_nhds hx) hP)
  let i : (⟨U, hopen⟩ : X.Opens) ⟶ V := homOfLE fun _ hy ↦ (hU hy).1
  exact ⟨⟨U, hopen⟩, hx, fun _ hy ↦ (hU hy).2, X.presheaf.map i.op a, fun y hy ↦
    (ha y (i.le hy)).trans (X.presheaf.germ_res_apply i y hy a).symm⟩

/-- Regularity at a point depends only on the raw function near that point. -/
lemma RegAt.congr (h : RegAt X x s) (e : ∀ᶠ y in 𝓝 x, s y = t y) : RegAt X x t := by
  obtain ⟨U, hx, hU, a, ha⟩ := h.exists_mem e
  exact ⟨U, hx, a, fun y hy ↦ (hU y hy).symm.trans (ha y hy)⟩

/-- Two regular raw functions agreeing at a point agree throughout some neighborhood. -/
lemma RegAt.eventuallyEq (hs : RegAt X x s) (ht : RegAt X x t) (h : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  rw [ha x hxU, hb x hxV] at h
  obtain ⟨W, hx, i, j, h'⟩ := X.presheaf.germ_eq x hxU hxV a b h
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [ha y (i.le hy), hb y (j.le hy), ← X.presheaf.germ_res_apply i y hy,
    ← X.presheaf.germ_res_apply j y hy, h']

/-- A raw function regular on an open set is represented there by a section. -/
lemma RegOn.exists_section {U : X.Opens} (h : RegOn X U s) :
    ∃ a : Γ(X, U), ∀ y hy, X.presheaf.germ U y hy a = s y := by
  choose V hx hV b hb using fun x : U ↦
    (h x x.2).exists_mem (P := (· ∈ U)) (U.isOpen.mem_nhds x.2)
  let i (x : U) : V x ⟶ U := homOfLE fun _ hy ↦ hV x _ hy
  have cov : U ≤ ⨆ x, V x := fun y hy ↦ le_iSup V ⟨y, hy⟩ (hx ⟨y, hy⟩)
  obtain ⟨a, ha, -⟩ := X.sheaf.existsUnique_gluing' V U i cov b (by
    intro x y
    apply TopCat.Presheaf.section_ext X.sheaf
    intro z hz
    refine (X.presheaf.germ_res_apply (homOfLE inf_le_left) z hz (b x)).trans
      (Eq.trans ?_ (X.presheaf.germ_res_apply (homOfLE inf_le_right) z hz (b y)).symm)
    exact (hb x z hz.1).symm.trans (hb y z hz.2))
  refine ⟨a, fun y hy ↦ ?_⟩
  let z : U := ⟨y, hy⟩
  calc
    X.presheaf.germ U y hy a = X.presheaf.germ (V z) y (hx z) (X.presheaf.map (i z).op a) :=
      (X.presheaf.germ_res_apply (i z) y (hx z) a).symm
    _ = X.presheaf.germ (V z) y (hx z) (b z) :=
      congrArg (fun t : Γ(X, V z) ↦ X.presheaf.germ (V z) y (hx z) t) (ha z)
    _ = s y := (hb z y (hx z)).symm

/-- The section on an open set obtained by gluing the local representatives of a raw function. -/
def RegOn.sectionOf {U : X.Opens} (h : RegOn X U s) : Γ(X, U) :=
  h.exists_section.choose

/-- The germs of the glued section recover the raw function on the open set. -/
@[simp] lemma RegOn.germ_sectionOf {U : X.Opens} (h : RegOn X U s) (y : X) (hy : y ∈ U) :
    X.presheaf.germ U y hy h.sectionOf = s y :=
  h.exists_section.choose_spec y hy

/-- Pullback along a scheme morphism preserves regularity at a point. -/
lemma RegAt.map (f : X ⟶ Y) (x : X) {s : Raw Y} (h : RegAt Y (f x) s) :
    RegAt X x (Hom.rawMap f s) := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨f ⁻¹ᵁ U, hx, f.app U a, fun y hy ↦ by
    rw [Hom.rawMap_apply, ha (f y) hy]
    exact f.germ_stalkMap_apply U y hy a⟩

/-- Pullback of a raw function regular on a set is regular on its preimage. -/
lemma RegOn.map (f : X ⟶ Y) {U : Set Y} {s : Raw Y} (h : RegOn Y U s) :
    RegOn X (f ⁻¹' U) (Hom.rawMap f s) :=
  fun x hx ↦ (h (f x) hx).map f x

/-- Regularity on a set restricts to any subset. -/
lemma RegOn.mono {U V : Set X} (h : RegOn X U s) (hle : V ⊆ U) : RegOn X V s :=
  fun y hy ↦ h y (hle hy)

/-- A raw function regular at a point is regular on some open neighborhood. -/
lemma RegAt.exists_regOn (h : RegAt X x s) : ∃ U : X.Opens, x ∈ U ∧ RegOn X U s := by
  obtain ⟨U, hx, a, ha⟩ := h
  exact ⟨U, hx, fun _ hy ↦ ⟨U, hy, a, ha⟩⟩

/-- Two regular raw functions are represented by sections on a common neighborhood. -/
lemma RegAt.exists₂ (hs : RegAt X x s) (ht : RegAt X x t) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a b : Γ(X, U)),
      (∀ y hy, s y = X.presheaf.germ U y hy a) ∧ ∀ y hy, t y = X.presheaf.germ U y hy b := by
  obtain ⟨U, hxU, a, ha⟩ := hs
  obtain ⟨V, hxV, b, hb⟩ := ht
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  exact ⟨U ⊓ V, ⟨hxU, hxV⟩, X.presheaf.map i.op a, X.presheaf.map j.op b,
    fun y hy ↦ (ha y (i.le hy)).trans (X.presheaf.germ_res_apply i y hy a).symm,
    fun y hy ↦ (hb y (j.le hy)).trans (X.presheaf.germ_res_apply j y hy b).symm⟩

variable {U : Set X}

/-- Negation preserves regularity at a point. -/
lemma RegAt.neg (hs : RegAt X x s) : RegAt X x (-s) := by
  obtain ⟨U, hx, a, ha⟩ := hs
  refine ⟨U, hx, -a, fun y hy ↦ ?_⟩
  change -s y = (X.presheaf.germ U y hy).hom (-a)
  rw [ha y hy, map_neg]

/-- Negation preserves regularity on a set. -/
lemma RegOn.neg (hs : RegOn X U s) : RegOn X U (-s) := fun y hy ↦ (hs y hy).neg

/-- Addition preserves regularity at a point. -/
lemma RegAt.add (hs : RegAt X x s) (ht : RegAt X x t) : RegAt X x (s + t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  refine ⟨V, hx, a + b, fun y hy ↦ ?_⟩
  change s y + t y = (X.presheaf.germ V y hy).hom (a + b)
  rw [ha y hy, hb y hy, map_add]

/-- Addition preserves regularity on a set. -/
lemma RegOn.add (hs : RegOn X U s) (ht : RegOn X U t) : RegOn X U (s + t) :=
  fun y hy ↦ (hs y hy).add (ht y hy)

/-- Subtraction preserves regularity at a point. -/
lemma RegAt.sub (hs : RegAt X x s) (ht : RegAt X x t) : RegAt X x (s - t) := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

/-- Subtraction preserves regularity on a set. -/
lemma RegOn.sub (hs : RegOn X U s) (ht : RegOn X U t) : RegOn X U (s - t) :=
  fun y hy ↦ (hs y hy).sub (ht y hy)

/-- Multiplication preserves regularity at a point. -/
lemma RegAt.mul (hs : RegAt X x s) (ht : RegAt X x t) : RegAt X x (s * t) := by
  obtain ⟨V, hx, a, b, ha, hb⟩ := hs.exists₂ ht
  refine ⟨V, hx, a * b, fun y hy ↦ ?_⟩
  change s y * t y = (X.presheaf.germ V y hy).hom (a * b)
  rw [ha y hy, hb y hy, map_mul]

/-- Multiplication preserves regularity on a set. -/
lemma RegOn.mul (hs : RegOn X U s) (ht : RegOn X U t) : RegOn X U (s * t) :=
  fun y hy ↦ (hs y hy).mul (ht y hy)

variable (X)

/-- The zero raw function is regular at every point. -/
@[simp] lemma regAt_zero (x : X) : RegAt X x 0 :=
  ⟨⊤, trivial, 0, fun y hy ↦ (map_zero (X.presheaf.germ ⊤ y hy).hom).symm⟩

/-- The unit raw function is regular at every point. -/
@[simp] lemma regAt_one (x : X) : RegAt X x 1 :=
  ⟨⊤, trivial, 1, fun y hy ↦ (map_one (X.presheaf.germ ⊤ y hy).hom).symm⟩

/-- The zero raw function is regular on every set. -/
@[simp] lemma regOn_zero (U : Set X) : RegOn X U 0 := fun y _ ↦ regAt_zero X y

/-- The unit raw function is regular on every set. -/
@[simp] lemma regOn_one (U : Set X) : RegOn X U 1 := fun y _ ↦ regAt_one X y

/-- The subring of raw functions regular at a point. -/
def regAtSubring (x : X) : Subring (Raw X) where
  carrier := {s | RegAt X x s}
  zero_mem' := regAt_zero X x
  one_mem' := regAt_one X x
  add_mem' := RegAt.add
  mul_mem' := RegAt.mul
  neg_mem' := RegAt.neg

variable {X}

/-- A regular raw function whose value at a point is a unit has a regular local inverse. -/
lemma RegAt.exists_inv (h : RegAt X x s) (u : IsUnit (s x)) :
    ∃ t, RegAt X x t ∧ ∀ᶠ y in 𝓝 x, s y * t y = 1 := by
  obtain ⟨a, ha⟩ := u.exists_right_inv
  obtain ⟨t, ht, he⟩ := exists_regAt X a
  refine ⟨t, ht, (h.mul ht).eventuallyEq (regAt_one X x) ?_⟩
  change s x * t x = 1
  rw [he, ha]

/-- A regular raw function that is a unit at a point is a unit at all nearby points. -/
lemma RegAt.eventually_isUnit (h : RegAt X x s) (u : IsUnit (s x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (s y) := by
  obtain ⟨t, _, ht⟩ := h.exists_inv u
  exact ht.mono fun y e ↦ isUnit_iff_exists.mpr ⟨t y, e, (mul_comm _ _).trans e⟩

end AbcDConjecture.AlgebraicGeometry.Scheme
