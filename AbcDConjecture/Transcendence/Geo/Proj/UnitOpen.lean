/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Topology.Sheaves.Stalks

/-!
# Nonvanishing open for raw sections

The nonvanishing open of a raw function is the interior of the set where its value is a unit.
This also applies to a raw function that is a regular section of a line bundle.
-/

@[expose] public section

namespace AbcDConjecture.AlgebraicGeometry.Scheme

noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

/-- The largest open set on which the raw function takes only unit values. -/
def unitOpen (s : Raw X) : X.Opens :=
  ⟨interior {x | IsUnit (s x)}, isOpen_interior⟩

variable {X} {x : X} {s : Raw X} {U : X.Opens}

lemma mem_unitOpen : x ∈ unitOpen X s ↔ ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  mem_interior_iff_mem_nhds

lemma isUnit_of_mem_unitOpen (h : x ∈ unitOpen X s) : IsUnit (s x) :=
  (mem_unitOpen.mp h).self_of_nhds

lemma RegAt.mem_unitOpen (h : RegAt X x s) :
    x ∈ unitOpen X s ↔ IsUnit (s x) :=
  ⟨isUnit_of_mem_unitOpen, fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

lemma le_unitOpen : U ≤ unitOpen X s ↔ ∀ x ∈ U, IsUnit (s x) :=
  ⟨fun h _ hx => isUnit_of_mem_unitOpen (h hx), fun h _ hx =>
    mem_unitOpen.mpr (mem_of_superset (U.isOpen.mem_nhds hx) (fun y hy => h y hy))⟩

lemma unitOpen_eq_top : unitOpen X s = ⊤ ↔ IsUnit s := by
  rw [eq_top_iff, le_unitOpen, Pi.isUnit_iff]
  simp

lemma unitOpen_congr {t : Raw X} (e : ∀ x ∈ U, s x = t x) :
    U ⊓ unitOpen X s = U ⊓ unitOpen X t := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [← e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)

variable (X)

@[simp] lemma unitOpen_one : unitOpen X 1 = ⊤ :=
  unitOpen_eq_top.mpr isUnit_one

@[simp] lemma unitOpen_zero : unitOpen X 0 = ⊥ :=
  bot_unique fun _ hx => (not_isUnit_zero (isUnit_of_mem_unitOpen hx)).elim

@[simp] lemma unitOpen_coe_unit (u : (Raw X)ˣ) : unitOpen X u = ⊤ :=
  unitOpen_eq_top.mpr u.isUnit

@[simp] lemma unitOpen_mul (s t : Raw X) :
    unitOpen X (s * t) = unitOpen X s ⊓ unitOpen X t := by
  ext x
  simp [mem_unitOpen, IsUnit.mul_iff, eventually_and]

lemma unitOpen_pow (s : Raw X) {n : ℕ} (hn : n ≠ 0) :
    unitOpen X (s ^ n) = unitOpen X s := by
  ext x
  simp [mem_unitOpen, isUnit_pow_iff hn]

variable {X}

@[simp]
lemma unitOpen_rawOf (X : Scheme.{u}) (U : X.Opens) (a : Γ(X, U)) :
    unitOpen X (rawOf X U a) = X.basicOpen a := by
  apply le_antisymm
  · intro x hx
    have hu := isUnit_of_mem_unitOpen hx
    by_cases h : x ∈ U
    · rw [rawOf_apply X a h] at hu
      exact (X.mem_basicOpen a x h).mpr hu
    · simp [rawOf, h] at hu
  · exact le_unitOpen.mpr fun x hx => by
      rw [rawOf_apply X a (X.basicOpen_le a hx)]
      exact (X.mem_basicOpen a x _).mp hx

lemma RegOn.unitOpen_eq (hs : RegOn X U s) :
    U ⊓ unitOpen X s = X.basicOpen hs.sectionOf := by
  rw [unitOpen_congr (t := rawOf X U hs.sectionOf)
    (fun x hx => by rw [rawOf_apply X _ hx, hs.germ_sectionOf]),
    unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le _)]

namespace Hom

variable (f : X ⟶ Y)

@[simp] lemma isUnit_rawMap (s : Raw Y) (x : X) :
    IsUnit (rawMap f s x) ↔ IsUnit (s (f x)) :=
  isUnit_map_iff (f.stalkMap x).hom _

lemma preimage_unitOpen_le (s : Raw Y) :
    f ⁻¹ᵁ unitOpen Y s ≤ unitOpen X (rawMap f s) :=
  le_unitOpen.mpr fun x hx => (isUnit_rawMap f s x).mpr
    (isUnit_of_mem_unitOpen (f.mem_preimage.mp hx))

lemma preimage_unitOpen_of_open (s : Raw Y) (ho : IsOpenMap f) :
    f ⁻¹ᵁ unitOpen Y s = unitOpen X (rawMap f s) := by
  refine le_antisymm (preimage_unitOpen_le f s) (fun x hx => ?_)
  rw [f.mem_preimage, mem_unitOpen]
  refine Eventually.filter_mono (ho.nhds_le x) (eventually_map.mpr ?_)
  exact (mem_unitOpen.mp hx).mono fun y => (isUnit_rawMap f s y).mp

/-! ## Restriction along open immersions -/

lemma rawMap_surjective_of_injective (hi : Function.Injective f)
    (hs : ∀ x, Function.Surjective (f.stalkMap x)) :
    Function.Surjective (rawMap f) := by
  intro t
  have (y : Y) : ∃ a, ∀ x e, stalkMapAt f x y e a = t x := by
    by_cases h : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨a, ha⟩ := hs x (t x)
      exact ⟨a, fun z e => by obtain rfl := hi e; exact ha⟩
    · exact ⟨0, fun x e => (h ⟨x, e⟩).elim⟩
  choose s hs using this
  exact ⟨s, funext fun x => hs (f x) x rfl⟩

lemma bijective_mapOs [IsOpenImmersion f] (x : X) : Function.Bijective (f.stalkMap x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

lemma rawMap_surjective [IsOpenImmersion f] : Function.Surjective (rawMap f) :=
  rawMap_surjective_of_injective f f.isOpenEmbedding.injective
    fun x => (bijective_mapOs f x).surjective

lemma regAt_rawMap_iff_of_open
    (ho : IsOpenMap f) (hi : ∀ x, Function.Injective (f.stalkMap x))
    (x : X) (s : Raw Y) :
    RegAt X x (rawMap f s) ↔ RegAt Y (f x) s := by
  refine ⟨?_, fun h => h.map f x⟩
  intro h
  obtain ⟨t, ht, e⟩ := exists_regAt Y (s (f x))
  have := (ht.map f x).eventuallyEq h (congrArg (f.stalkMap x) e)
  exact ht.congr (Eventually.filter_mono (ho.nhds_le x)
    (eventually_map.mpr (this.mono fun z hz => hi z hz)))

lemma regAt_rawMap_iff [IsOpenImmersion f] (x : X) (s : Raw Y) :
    RegAt X x (rawMap f s) ↔ RegAt Y (f x) s :=
  regAt_rawMap_iff_of_open f f.isOpenEmbedding.isOpenMap
    (fun y => (bijective_mapOs f y).injective) x s

end Hom

end

end AbcDConjecture.AlgebraicGeometry.Scheme
