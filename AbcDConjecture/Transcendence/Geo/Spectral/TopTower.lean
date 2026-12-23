/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Spectral.Basic
public import Mathlib.Order.Directed
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.QuasiSeparated
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Hom
import Mathlib.Basic.FunLike.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Map
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.SetNotation
import Mathlib.Tactic.Choose
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Bases
import Mathlib.Topology.Constructions
import Mathlib.Topology.Continuous
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.Spectral.Prespectral

/-! # Towers of topological spaces

A cone of spectral spaces and spectral maps is limiting if compatible families of points lift
and the projections detect specializations. Pullbacks of compact opens from the stages form a
basis, and patch-closed conditions that are impossible at the limit are already impossible at a
finite stage.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence

open Set Filter Topology TopologicalSpace Spectral

universe u v w

/-- An inverse system of spaces indexed by a preorder, with a cone from a space `tip`. -/
structure TopTower (I : Type w) [Preorder I] where
  /-- The space at each stage. -/
  obj : I → Type u
  /-- The space at the vertex of the cone. -/
  tip : Type v
  [topObj : ∀ i, TopologicalSpace (obj i)]
  [topTip : TopologicalSpace tip]
  /-- The transition map from a later stage to an earlier one. -/
  step {i j : I} (h : i ≤ j) : C(obj j, obj i)
  /-- The projection from the cone vertex to a stage. -/
  proj (i : I) : C(tip, obj i)
  /-- The transition at a single stage is the identity. -/
  step_refl (i : I) : step (le_refl i) = ContinuousMap.id _
  /-- Transition maps compose along the preorder. -/
  step_trans {i j k : I} (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = (step h).comp (step h')
  /-- The projections commute with the transition maps. -/
  step_proj {i j : I} (h : i ≤ j) : (step h).comp (proj j) = proj i

namespace TopTower

attribute [instance] topObj topTip

variable {I : Type*} [Preorder I] (T : TopTower I) {i j k : I}

/-- Transition maps compose pointwise. -/
@[simp] lemma step_step (h : i ≤ j) (g : j ≤ k) (x : T.obj k) :
    T.step h (T.step g x) = T.step (h.trans g) x :=
  DFunLike.congr_fun (T.step_trans h g).symm x

/-- The projections commute pointwise with the transition maps. -/
@[simp] lemma step_proj_apply (h : i ≤ j) (x : T.tip) :
    T.step h (T.proj j x) = T.proj i x :=
  DFunLike.congr_fun (T.step_proj h) x

/-- A cone of spectral spaces and spectral maps is limiting if compatible families of points
lift to the cone vertex and the projections jointly detect specialization. -/
structure IsSpectralLimit : Prop where
  /-- The spaces at the stages are spectral. -/
  obj : ∀ i, SpectralSpace (T.obj i)
  /-- The cone vertex is spectral. -/
  tip : SpectralSpace T.tip
  /-- The transition maps are spectral. -/
  step {i j : I} (h : i ≤ j) : IsSpectralMap (T.step h)
  /-- The projections are spectral. -/
  proj (i : I) : IsSpectralMap (T.proj i)
  /-- Every compatible family of points lifts to the limit. -/
  points (x : ∀ i, T.obj i)
      (hx : ∀ ⦃i j⦄ (h : i ≤ j), T.step h (x j) = x i) :
    ∃ y, ∀ i, T.proj i y = x i
  /-- Specialization can be checked after projecting to each stage. -/
  detect {x y : T.tip} : (∀ i, T.proj i x ⤳ T.proj i y) → x ⤳ y

/-- The subsets of the cone vertex pulled back from compact opens in individual stages. -/
def base : Set (Set T.tip) :=
  {U | ∃ i, ∃ s : Set (T.obj i), IsOpen s ∧ IsCompact s ∧ T.proj i ⁻¹' s = U}

namespace IsSpectralLimit

variable {T} (L : T.IsSpectralLimit)

include L

/-- Points of a spectral limit are determined by their projections. -/
lemma ext {x y : T.tip} (h : ∀ i, T.proj i x = T.proj i y) : x = y := by
  have := L.tip
  apply Inseparable.eq
  apply Specializes.antisymm <;> apply L.detect <;> intro i <;> rw [h]

/-- The pullbacks of compact opens from the stages generate the limit topology. -/
lemma subbasis : T.topTip = generateFrom T.base := by
  have := L.tip
  apply subbasis_of_specializes
  · rintro _ ⟨i, s, ho, hc, rfl⟩
    exact ⟨ho.preimage (T.proj i).continuous, (L.proj i).isCompact_preimage_of_isOpen ho hc⟩
  · intro x y h
    refine L.detect fun i => ?_
    have := L.obj i
    exact (specializes_iff_subbasis PrespectralSpace.isTopologicalBasis.eq_generateFrom).mpr
      fun s ⟨ho, hc⟩ => h _ ⟨i, s, ho, hc, rfl⟩

section

variable {X : Type*} [TopologicalSpace X]

/-- Continuity into the limit is equivalent to continuity after all projections. -/
lemma continuous_iff {f : X → T.tip} : Continuous f ↔ ∀ i, Continuous (T.proj i ∘ f) := by
  refine ⟨fun h i => (T.proj i).continuous.comp h, fun h => ?_⟩
  rw [L.subbasis, continuous_generateFrom_iff]
  rintro _ ⟨i, s, ho, -, rfl⟩
  exact ho.preimage (h i)

/-- The universal property of the limit among topological spaces. -/
lemma lift (f : ∀ i, C(X, T.obj i)) (hf : ∀ ⦃i j⦄ (h : i ≤ j), (T.step h).comp (f j) = f i) :
    ∃! g : C(X, T.tip), ∀ i, (T.proj i).comp g = f i := by
  choose g hg using fun x => L.points (fun i => f i x)
    (fun _ _ h => DFunLike.congr_fun (hf h) x)
  have hg_cont : Continuous g := L.continuous_iff.mpr fun i => by
    rw [show T.proj i ∘ g = f i from funext (fun x => hg x i)]
    exact (f i).continuous
  exact ⟨⟨g, hg_cont⟩, fun i => ContinuousMap.ext (fun x => hg x i),
    fun _ h => ContinuousMap.ext fun x =>
      L.ext fun i => (DFunLike.congr_fun (h i) x).trans (hg x i).symm⟩

end

variable [IsDirectedOrder I]

/-- Two basic opens of the limit can be represented by compact opens from the same stage. -/
lemma sync {U V : Set T.tip} (hu : U ∈ T.base) (hv : V ∈ T.base) :
    ∃ i, (∃ s, IsOpen s ∧ IsCompact s ∧ T.proj i ⁻¹' s = U) ∧
      ∃ t, IsOpen t ∧ IsCompact t ∧ T.proj i ⁻¹' t = V := by
  obtain ⟨i, s, ho, hc, rfl⟩ := hu
  obtain ⟨j, t, ho', hc', rfl⟩ := hv
  obtain ⟨k, h, h'⟩ := exists_ge_ge i j
  exact ⟨k, ⟨_, ho.preimage (T.step h).continuous,
    (L.step h).isCompact_preimage_of_isOpen ho hc, by ext; simp⟩,
    _, ho'.preimage (T.step h').continuous, (L.step h').isCompact_preimage_of_isOpen ho' hc',
    by ext; simp⟩

/-- The pullbacks of compact opens from the stages form a topological basis. -/
lemma basis [Nonempty I] : IsTopologicalBasis T.base := by
  apply isTopologicalBasis_of_subbasis_of_finiteInter L.subbasis
  constructor
  · let i : I := Classical.ofNonempty
    have := L.obj i
    exact ⟨i, _, isOpen_univ, isCompact_univ, rfl⟩
  · intro U hu V hv
    obtain ⟨i, ⟨s, ho, hc, rfl⟩, t, ho', hc', rfl⟩ := L.sync hu hv
    have := L.obj i
    exact ⟨i, _, ho.inter ho', QuasiSeparatedSpace.inter_isCompact s t ho hc ho' hc', rfl⟩

/-- If compatible patch-closed conditions have no simultaneous solution at the limit, some
condition at or after any specified cutoff already has no solution. -/
theorem detect_empty {b : I} (A : ∀ j, i ≤ j → Set (T.obj j))
    (hp : ∀ j h, IsPatchClosed (A j h))
    (hm : ∀ ⦃j k⦄ (h : i ≤ j) (e : j ≤ k), MapsTo (T.step e) (A k (h.trans e)) (A j h))
    (hempty : ∀ x, ¬ ∀ j h, T.proj j x ∈ A j h) (hb : i ≤ b) :
    ∃ j, ∃ e : b ≤ j, A j (hb.trans e) = ∅ := by
  classical
  have : Nonempty I := ⟨i⟩
  by_contra h
  choose k hbk hk using fun j => exists_ge_ge b j
  choose y hy using fun j => nonempty_iff_ne_empty.mpr (fun e => h ⟨k j, hbk j, e⟩)
  let f (j l : I) : T.obj j :=
    if h : j ≤ k l then T.step h (y l) else T.step (hk j) (y j)
  let u := Ultrafilter.of (atTop : Filter I)
  have eventually (j : I) : ∀ᶠ l in (u : Filter I), j ≤ k l :=
    Ultrafilter.of_le _ ((eventually_ge_atTop j).mono fun l h => h.trans (hk l))
  have := L.obj
  let x (j : I) := Spectral.lim (u.map (f j))
  have hx {j m} (h : j ≤ m) : T.step h (x m) = x j := by
    dsimp only [x]
    rw [← Spectral.lim_map (L.step h), Ultrafilter.map_map]
    refine congrArg Spectral.lim (Ultrafilter.coe_inj.mp (Filter.map_congr ?_))
    exact (eventually m).mono (fun l hl => by simp [f, hl, h.trans hl])
  obtain ⟨z, hz⟩ := L.points x @hx
  refine hempty z fun j h => ?_
  rw [hz]
  refine isPatchClosed_iff_lim.mp (hp _ _) _ ?_
  change ∀ᶠ l in (u : Filter I), f j l ∈ _
  exact (eventually j).mono fun l hl => by simpa [f, hl] using hm h hl (hy l)

end IsSpectralLimit

/-! ## Intersections in a fixed spectral space -/

end TopTower

end AbcDConjecture.Transcendence
