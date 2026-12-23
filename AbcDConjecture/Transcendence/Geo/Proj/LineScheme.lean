/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LinePull
public import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Line bundles on schemes

For a line bundle `L` on a scheme, `L.RegAt x s`, `L.RegOn U s`, and `L.Reg s` express regularity
of the raw section `s` at `x`, on `U`, and globally.

* `Hom.lineMap f` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : (Raw X)ˣ, principalLine X u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence

variable {X Y Z : Scheme.{0}}

namespace AbcDConjecture.AlgebraicGeometry.Scheme

/-- Line bundles over the structure sheaf on the topological site of `X`. -/
abbrev Line (X : Scheme.{0}) := LineBundle (𝒪 X)

/-- The line bundle with a global frame given by a unit raw function. -/
abbrev principalLine (X : Scheme.{0}) : (Raw X)ˣ →* Line X :=
  LineBundle.principal (𝒪 X)

theorem reg_principalLine (X : Scheme.{0}) (u : (Raw X)ˣ) : (principalLine X u).Reg u.val :=
  LineBundle.reg_principal (𝒪 X) u

theorem RegAt.line {x : X} {s : Raw X} (h : RegAt X x s) : (1 : Line X).RegAt x s :=
  h.to𝒪

theorem RegOn.line {U} {s : Raw X} (h : RegOn X U s) : (1 : Line X).RegOn U s :=
  h.to𝒪

namespace Hom

/-- Pullback of line bundles along a scheme morphism. -/
def lineMap (f : X ⟶ Y) : Line Y →* Line X :=
  (map𝒪 f).lineMap

@[simp]
theorem id_lineMap (X : Scheme.{0}) :
    lineMap (𝟙 X) = MonoidHom.id _ :=
  (congrArg RingSh.Map.lineMap (map𝒪_id (X := X))).trans
    (RingSh.Map.topId_lineMap (R := 𝒪 X))

@[simp]
theorem comp_lineMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    lineMap (f ≫ g) = (lineMap f).comp (lineMap g) :=
  (congrArg RingSh.Map.lineMap (map𝒪_comp f g)).trans
    (RingSh.Map.topComp_lineMap (map𝒪 f) (map𝒪 g))

end Hom

end AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Transcendence.LineBundle

open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw principalLine regAt_𝒪 regOn_𝒪 unitOpen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap map𝒪 rawMap)

section

variable {L M : Line X} {s t : Raw X} {u : (Raw X)ˣ} {x : X} {U : Set X}

theorem RegAt.scheme (h : (1 : Line X).RegAt x s) : Scheme.RegAt X x s :=
  (regAt_𝒪 X).mp h

theorem RegOn.scheme (h : (1 : Line X).RegOn U s) : Scheme.RegOn X U s :=
  (regOn_𝒪 X).mp h

theorem RegAt.frame_iff' (hu : L.RegAt x u.val) :
    L.RegAt x s ↔ Scheme.RegAt X x (↑(u⁻¹) * s) :=
  hu.frame_iff.trans (regAt_𝒪 X)

theorem RegOn.frame_iff' (hu : L.RegOn U u.val) :
    L.RegOn U s ↔ Scheme.RegOn X U (↑(u⁻¹) * s) :=
  ⟨fun h _ hx => (hu hx).frame_iff'.mp (h hx),
    fun h _ hx => (hu hx).frame_iff'.mpr (h _ hx)⟩

theorem RegAt.left_mul' (hs : L.RegAt x s) (ht : Scheme.RegAt X x t) :
    L.RegAt x (t * s) :=
  hs.left_mul ht.to𝒪

theorem Reg.left_mul' (hs : L.Reg s) (ht : ∀ x, Scheme.RegAt X x t) :
    L.Reg (t * s) :=
  hs.left_mul fun x => (ht x).to𝒪

theorem isomorphic_iff :
    L.Isomorphic M ↔ ∃ u, principalLine X u * L = M :=
  Iff.rfl

theorem Reg.eq_principalLine (h : L.Reg u.val) : L = principalLine X u :=
  h.eq_principal

@[simp] theorem reg_principalLine_mul :
    (principalLine X u * L).Reg (u.val * s) ↔ L.Reg s :=
  reg_principal_mul

theorem exists_frame' (L : Line X) (x : X) :
    ∃ u : (Raw X)ˣ, L.RegAt x u.val :=
  L.exists_frame x

theorem RegAt.mem_unitOpen (h : L.RegAt x s) : x ∈ unitOpen X s ↔ IsUnit (s x) :=
  ⟨Scheme.isUnit_of_mem_unitOpen,
    fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

theorem Reg.mem_unitOpen (h : L.Reg s) : x ∈ unitOpen X s ↔ IsUnit (s x) :=
  (h x).mem_unitOpen

end

section

variable (f : X ⟶ Y) {L M : Line Y} {s : Raw Y} {U : Set Y}

theorem RegAt.pull (x : X) (h : L.RegAt (f x) s) :
    (lineMap f L).RegAt x (rawMap f s) :=
  (map𝒪 f).regAt_lineMap h

theorem RegOn.pull (h : L.RegOn U s) :
    (lineMap f L).RegOn (f ⁻¹' U) (rawMap f s) :=
  (map𝒪 f).regOn_lineMap h

theorem Reg.pull (h : L.Reg s) : (lineMap f L).Reg (rawMap f s) :=
  (map𝒪 f).reg_lineMap h

theorem Isomorphic.pull (h : L.Isomorphic M) :
    (lineMap f L).Isomorphic (lineMap f M) :=
  (map𝒪 f).isomorphic_lineMap h

theorem Reg.preimage_unitOpen (h : L.Reg s) :
    f ⁻¹ᵁ unitOpen Y s = unitOpen X (rawMap f s) := by
  ext x
  change f x ∈ unitOpen Y s ↔ x ∈ unitOpen X (rawMap f s)
  rw [h.mem_unitOpen, (h.pull f).mem_unitOpen, Scheme.Hom.isUnit_rawMap]

variable [IsOpenImmersion f]

theorem regAt_pull_iff (x : X) :
    (lineMap f L).RegAt x (rawMap f s) ↔ L.RegAt (f x) s := by
  obtain ⟨u, hu⟩ : ∃ u : (Raw Y)ˣ, L.RegAt (f x) u.val := L.exists_frame (f x)
  have hv : (lineMap f L).RegAt x (Units.map (rawMap f).toMonoidHom u).val := hu.pull f x
  rw [hv.frame_iff', hu.frame_iff', ← map_inv, ← Scheme.Hom.regAt_rawMap_iff f, map_mul]
  rfl

theorem reg_pull_iff :
    (lineMap f L).Reg (rawMap f s) ↔ L.RegOn (Set.range f) s := by
  simp [Reg, RegOn, regAt_pull_iff]

theorem exists_of_reg_pull {t : Raw X} (h : (lineMap f L).Reg t) :
    ∃ s, L.RegOn (Set.range f) s ∧ rawMap f s = t := by
  obtain ⟨s, rfl⟩ := Scheme.Hom.rawMap_surjective f t
  exact ⟨s, (reg_pull_iff f).mp h, rfl⟩

end

variable {L M : Line X}

theorem reg_pull_ι {s : Raw X} (U : X.Opens) :
    (lineMap U.ι L).Reg (rawMap U.ι s) ↔ L.RegOn U s := by
  rw [reg_pull_iff, U.range_ι]

end AbcDConjecture.Transcendence.LineBundle
