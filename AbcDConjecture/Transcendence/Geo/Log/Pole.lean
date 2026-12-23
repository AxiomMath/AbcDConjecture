/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Et.Gen
public import AbcDConjecture.Transcendence.Geo.Log.GenericStalk
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Top
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.TopSite.Reg
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Data.Finsupp.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-!
# Pole test for vector bundles

A section of a vector bundle on an integral scheme is determined by its germ
at the generic point. In the locally Noetherian normal case, extension from
the generic point can be checked at the stalks that are discrete valuation rings.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Topology Filter

namespace AbcDConjecture.AlgebraicGeometry.Scheme

/-- A regular raw function has compatible values under generization. -/
lemma RegAt.stalkSpecializes_apply {X : Scheme} {x y : X} {r : Raw X}
    (hr : RegAt X x r) (h : y ⤳ x) :
    (X.presheaf.stalkSpecializes h).hom (r x) = r y := by
  obtain ⟨U, hx, f, hf⟩ := hr
  rw [hf x hx, hf y (h.mem_open U.isOpen hx)]
  exact X.presheaf.germ_stalkSpecializes_apply hx h f

end AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Transcendence

open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪 exists_regAt stalkSpecializes_injective)

namespace Site.Gen

section Top

variable {X : Type} [TopologicalSpace X] {x y : X}
variable (g : (TopSite X).Gen x y)

/-- Generization sends the value of a regular section to its value at the new point. -/
lemma act_regAt {A : X → Type*} {a : TopSheets A} {s : ∀ z, A z} (h : a.RegAt x s) :
    g.act a (s x) = s y := by
  obtain ⟨U, hx, hs⟩ := h
  exact g.act_good hs ⟨hx⟩

include g in
/-- Every neighborhood of a point contains its generizations. -/
lemma mem_of_nhds {U : Set X} (h : U ∈ 𝓝 x) : y ∈ U :=
  mem_of_mem_nhds (g.specializes h)

variable {R : RingSh (TopSite X)} {M N : ModSh R}

/-- Generization on modules acts on the values of regular sections. -/
lemma actMod_regAt {s : M.Raw} (h : M.RegAt x s) :
    g.actMod M (s x) = s y := g.act_regAt h

/-- A regular family of linear maps commutes with generization. -/
lemma actMod_homRegOn {U : Set X} {f : ∀ z, M z →ₗ[R z] N z} (hf : M.HomRegOn N U f)
    (hx : x ∈ U) (m : M x) :
    g.actMod N (f x m) = f y (g.actMod M m) := by
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt m
  rw [g.actMod_regAt hs]
  exact g.actMod_regAt (hf hx hs)

/-- On a free module, generization acts on each coordinate by the ring generization. -/
lemma actMod_free {ι : Type*} (b : ι →₀ R x) (i : ι) :
    g.actMod (R.free ι) b i = g.actRing R (b i) := by
  obtain ⟨s, hs, rfl⟩ := (R.free ι).exists_regAt b
  rw [g.actMod_regAt hs]
  exact (g.act_regAt ((RingSh.free_regAt_iff.mp hs).1 i)).symm

/-- Generization is injective for a locally free module if it is injective on scalars. -/
lemma actMod_injective_of_freeAt {ι : Type*} (h : M.FreeAt x ι)
    (hinj : Function.Injective (g.actRing R)) :
    Function.Injective (g.actMod M) := by
  obtain ⟨U, hU, f, hf, hbij⟩ := h
  have hx := mem_of_mem_nhds hU
  have hy := g.mem_of_nhds hU
  intro m m' e
  obtain ⟨b, rfl⟩ := (hbij x hx).surjective m
  obtain ⟨b', rfl⟩ := (hbij x hx).surjective m'
  rw [g.actMod_homRegOn hf hx, g.actMod_homRegOn hf hx] at e
  refine congrArg (f x) (Finsupp.ext fun i => hinj ?_)
  rw [← g.actMod_free, ← g.actMod_free, (hbij y hy).injective e]

/-- The injectivity criterion for generization on vector bundles. -/
lemma actMod_injective_of_VBAt (h : M.VBAt x)
    (hinj : Function.Injective (g.actRing R)) :
    Function.Injective (g.actMod M) := by
  obtain ⟨ι, -, hi⟩ := h
  exact g.actMod_injective_of_freeAt hi hinj

end Top

variable {X : AlgebraicGeometry.Scheme.{0}} {x y : X}
variable (g : (TopSite X).Gen x y)

/-- Generization for the structure sheaf agrees with the canonical map on stalks. -/
lemma actRing_𝒪 (a : X.presheaf.stalk x) :
    g.actRing (𝒪 X) a = (X.presheaf.stalkSpecializes g.specializes).hom a := by
  obtain ⟨s, hs, rfl⟩ := exists_regAt X a
  exact (g.act_regAt hs.to𝒪).trans (hs.stalkSpecializes_apply g.specializes).symm

/-- The action on the structure sheaf is injective on an integral scheme. -/
lemma actRing_𝒪_injective [IsIntegral X] : Function.Injective (g.actRing (𝒪 X)) := by
  intro a b h
  rw [g.actRing_𝒪, g.actRing_𝒪] at h
  exact stalkSpecializes_injective X g.specializes h

end Site.Gen

section Generic

variable {X : Type} [TopologicalSpace X] [QuasiSober X] [IrreducibleSpace X]

/-- Generization to the generic point. -/
def genericGen (x : X) : (TopSite X).Gen x (genericPoint X) :=
  .ofSpecializes ((genericPoint_spec X).specializes trivial)

namespace Sheets

variable {A : X → Type*} {a : TopSheets A}

/-- Equality of generizations implies equality of regular sections at the point
if the map to the generic stalk is injective there. -/
lemma eq_of_generic {x : X} (hinj : Function.Injective ((genericGen x).act a))
    {s t} (hs : a.RegAt x s) (ht : a.RegAt x t)
    (he : s (genericPoint X) = t (genericPoint X)) : s x = t x := by
  rw [← (genericGen x).act_regAt hs, ← (genericGen x).act_regAt ht] at he
  exact hinj he

/-- A generic value extends globally if it lies in every stalk's image and
all the maps to the generic stalk are injective. -/
lemma exists_of_generic
    (hinj : ∀ x, Function.Injective ((genericGen x).act a))
    (v : A (genericPoint X)) (hv : ∀ x, v ∈ Set.range ((genericGen x).act a)) :
    ∃ s, a.RegOn Set.univ s ∧ s (genericPoint X) = v := by
  choose s hs using hv
  have : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  have hr (x) : a.RegAt x s := by
    obtain ⟨t, ht, e⟩ := a.exists_regAt (s x)
    refine ht.congr ?_
    have he := (genericGen x).act_regAt ht
    rw [e, hs] at he
    filter_upwards [ht.eventually] with y hy
    apply hinj y
    rw [hs, (genericGen y).act_regAt hy, he]
  exact ⟨s, fun x _ => hr x,
    ((genericGen _).act_regAt (hr (genericPoint X))).symm.trans (hs _)⟩

end Sheets

end Generic

namespace ModSh

variable {X : AlgebraicGeometry.Scheme.{0}} [IsIntegral X] {M : ModSh (𝒪 X)}
variable {x : X}

/-- The map from a vector bundle stalk to the generic stalk is injective. -/
lemma VBAt.generic_injective (hm : M.VBAt x) :
    Function.Injective ((genericGen x).actMod M) :=
  (genericGen x).actMod_injective_of_VBAt hm (genericGen x).actRing_𝒪_injective

/-- Vector bundle sections agreeing generically agree wherever both are regular. -/
lemma VBAt.eq_of_generic (hm : M.VBAt x)
    {s t} (hs : M.RegAt x s) (ht : M.RegAt x t)
    (he : s (genericPoint X) = t (genericPoint X)) : s x = t x :=
  Sheets.eq_of_generic hm.generic_injective hs ht he

/-- For a locally free module, the pole test at `x` reduces to the scalar pole
test in each coordinate of a local trivialization. -/
lemma FreeAt.generic_of_dvr {ι : Type*} (hm : M.FreeAt x ι)
    [IsNoetherianRing (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)]
    (v : M (genericPoint X))
    (hv : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.presheaf.stalk y) →
      v ∈ Set.range ((genericGen y).actMod M)) :
    v ∈ Set.range ((genericGen x).actMod M) := by
  obtain ⟨U, hU, f, hf, hbij⟩ := hm
  have he := (genericGen x).mem_of_nhds hU
  obtain ⟨b, rfl⟩ := (hbij _ he).surjective v
  let j := (genericGen x).actRing (𝒪 X)
  suffices b ∈ Set.range (Finsupp.mapRange j (map_zero j)) by
    obtain ⟨c, rfl⟩ := this
    refine ⟨f x c, ?_⟩
    rw [(genericGen x).actMod_homRegOn hf (mem_of_mem_nhds hU)]
    exact congrArg _ (Finsupp.ext fun i => (genericGen x).actMod_free c i)
  rw [Finsupp.range_mapRange]
  intro i
  obtain ⟨r, hr⟩ := AbcDConjecture.AlgebraicGeometry.Scheme.generic_of_dvr X (b i) x (by
    intro y h hd
    have hy := mem_of_mem_nhds (h hU)
    obtain ⟨w, hw⟩ := hv y h hd
    obtain ⟨c, rfl⟩ := (hbij _ hy).surjective w
    rw [(genericGen y).actMod_homRegOn hf hy] at hw
    refine ⟨c i, ?_⟩
    rw [← (hbij _ he).injective hw, (genericGen y).actMod_free]
    exact ((genericGen y).actRing_𝒪 _).symm)
  exact ⟨r, ((genericGen x).actRing_𝒪 r).trans hr⟩

/-- Extension from the generic point. -/
lemma VB.exists_of_dvr (hm : M.VB)
    (hn : ∀ x, IsNoetherianRing (X.presheaf.stalk x))
    (hi : ∀ x, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : M (genericPoint X))
    (hv : ∀ y, IsDiscreteValuationRing (X.presheaf.stalk y) →
      v ∈ Set.range ((genericGen y).actMod M)) :
    ∃ s, M.RegOn Set.univ s ∧ s (genericPoint X) = v :=
  Sheets.exists_of_generic (fun x => (hm x).generic_injective) v fun x => by
    have := hn x
    have := hi x
    obtain ⟨ι, -, hf⟩ := hm x
    exact hf.generic_of_dvr v fun y _ => hv y

end ModSh

end AbcDConjecture.Transcendence
