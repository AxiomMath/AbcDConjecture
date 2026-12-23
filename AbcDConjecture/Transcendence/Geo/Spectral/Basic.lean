/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Ultrafilter
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.QuasiSeparated
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Topology.Spectral.Prespectral
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Map
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.Bases
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Sober
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.WithTopology

/-!
# Spectral spaces via ultrafilters

In a spectral space each ultrafilter has a unique limit in the patch (constructible) topology,
characterized by the compact opens it contains. Conversely, existence of such limits can be used to
recognize spectral spaces by testing on a subbasis.

Patch-closed subspaces and the inverse limits considered here are spectral.
-/

@[expose] public section
noncomputable section

open Topology TopologicalSpace Set Filter

namespace AbcDConjecture.Transcendence.Spectral

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem le_nhds_iff_subbasis {B : Set (Set X)}
    (hB : ‹TopologicalSpace X› = generateFrom B) {x : X} {F : Filter X} :
    F ≤ 𝓝 x ↔ ∀ s ∈ B, x ∈ s → s ∈ F := by
  rw [hB]
  simpa only [tendsto_id', preimage_id] using
    (tendsto_nhds_generateFrom_iff (m := id) (f := F) (g := B) (b := x))

/-- The patch-topology limit. -/
def IsLimit (u : Ultrafilter X) (x : X) : Prop :=
  ∀ ⦃s : Set X⦄, IsOpen s → IsCompact s → (x ∈ s ↔ s ∈ u)

theorem isLimit_iff {u : Ultrafilter X} {x : X} :
    IsLimit u x ↔ (u : Filter X) ≤ @nhds X (constructibleTopology X) x := by
  rw [@le_nhds_iff_subbasis X (constructibleTopology X) (constructibleTopologySubbasis X) rfl]
  simp only [Ultrafilter.mem_coe]
  constructor
  · rintro h s (⟨ho, hc⟩ | ⟨ho, hc⟩) hx
    · exact (h ho hc).1 hx
    · by_contra hs
      exact ((h ho.isOpen_compl hc).2 (Ultrafilter.compl_mem_iff_notMem.mpr hs)) hx
  · intro h s ho hc
    refine ⟨h s (.inl ⟨ho, hc⟩), not_imp_not.mp fun hx => ?_⟩
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (h sᶜ (.inr ⟨ho.isClosed_compl, by rwa [compl_compl]⟩) hx)

theorem IsLimit.le_nhds [PrespectralSpace X] {u : Ultrafilter X} {x : X}
    (h : IsLimit u x) : (u : Filter X) ≤ 𝓝 x :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => (h ho hc).mp hx

theorem IsLimit.specializes [PrespectralSpace X] {u : Ultrafilter X} {x y : X}
    (h : IsLimit u x) (hy : (u : Filter X) ≤ 𝓝 y) : x ⤳ y :=
  PrespectralSpace.isTopologicalBasis.nhds_hasBasis.ge_iff.mpr
    fun _ ⟨⟨ho, hc⟩, hx⟩ => ho.mem_nhds ((h ho hc).mpr (hy (ho.mem_nhds hx)))

theorem IsLimit.unique [PrespectralSpace X] [T0Space X] {u : Ultrafilter X} {x y : X}
    (hx : IsLimit u x) (hy : IsLimit u y) : x = y :=
  ((hx.specializes hy.le_nhds).antisymm (hy.specializes hx.le_nhds)).eq

theorem IsLimit.map {u : Ultrafilter X} {x : X} (h : IsLimit u x) {f : X → Y}
    (hf : IsSpectralMap f) : IsLimit (u.map f) (f x) :=
  fun _ ho hc => h (ho.preimage hf.continuous) (hf.isCompact_preimage_of_isOpen ho hc)

theorem compactSpace_constructibleTopology [SpectralSpace X] :
    @CompactSpace X (constructibleTopology X) :=
  @Function.Surjective.compactSpace _ _ _ (constructibleTopology X) _
    (WithTopology.continuous_ofTopology _) compactSpace_withConstructibleTopology
    (WithTopology.ofTopology_surjective _)

/-- Patch-topology limit. -/
def lim (u : Ultrafilter X) : X :=
  @Ultrafilter.lim _ (constructibleTopology X) u

theorem isLimit_lim [SpectralSpace X] (u : Ultrafilter X) : IsLimit u (lim u) :=
  isLimit_iff.mpr
    (@Ultrafilter.le_nhds_lim _ (constructibleTopology X) compactSpace_constructibleTopology u)

theorem lim_map [SpectralSpace X] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) (u : Ultrafilter X) : lim (u.map f) = f (lim u) :=
  (isLimit_lim _).unique ((isLimit_lim _).map hf)

section subbasis

variable {B : Set (Set X)}

theorem specializes_iff_subbasis (hB : ‹TopologicalSpace X› = generateFrom B)
    {x y : X} :
    x ⤳ y ↔ ∀ s ∈ B, y ∈ s → x ∈ s := by
  rw [specializes_iff_pure, le_nhds_iff_subbasis hB]
  simp only [mem_pure]

end subbasis

/-! ## Patch-closed sets -/

/-- Closed for the constructible topology. -/
def IsPatchClosed (s : Set X) : Prop := IsClosed[constructibleTopology X] s

theorem isPatchClosed_iff {s : Set X} :
    IsPatchClosed s ↔ ∀ (x : X) (u : Ultrafilter X), IsLimit u x → s ∈ u → x ∈ s := by
  simp only [isLimit_iff]
  exact @isClosed_iff_ultrafilter _ _ (constructibleTopology X)

theorem isPatchClosed_iff_lim [SpectralSpace X] {s : Set X} :
    IsPatchClosed s ↔ ∀ u : Ultrafilter X, s ∈ u → lim u ∈ s := by
  rw [isPatchClosed_iff]
  exact ⟨fun h u => h _ _ (isLimit_lim u),
    fun h x u hx => hx.unique (isLimit_lim u) ▸ h u⟩

theorem isPatchClosed_of_isClosed [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsPatchClosed s :=
  isPatchClosed_iff.mpr fun x u hx => isClosed_iff_ultrafilter.mp hs x u hx.le_nhds

theorem IsPatchClosed.preimage {s : Set Y} (hs : IsPatchClosed s) {f : X → Y}
    (hf : IsSpectralMap f) : IsPatchClosed (f ⁻¹' s) :=
  isPatchClosed_iff.mpr fun _ _ hx hu => isPatchClosed_iff.mp hs _ _ (hx.map hf) hu

theorem t2Space_constructibleTopology [PrespectralSpace X] [T0Space X] :
    @T2Space X (constructibleTopology X) := by
  apply (@t2Space_iff_disjoint_nhds X (constructibleTopology X)).mpr
  intro x y h F hx hy
  by_cases hb : F = ⊥
  · exact le_of_eq hb
  · have : F.NeBot := ⟨hb⟩
    have hu := Ultrafilter.of_le F
    exact (h ((isLimit_iff.mpr (hu.trans hx)).unique
      (isLimit_iff.mpr (hu.trans hy)))).elim

theorem continuous_patch {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  (@continuous_iff_isClosed _ _ (constructibleTopology X) (constructibleTopology Y) _).mpr
    fun _ h => IsPatchClosed.preimage h hf

theorem IsPatchClosed.isCompact_patch [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    @IsCompact X (constructibleTopology X) s :=
  @IsClosed.isCompact _ (constructibleTopology X) _ compactSpace_constructibleTopology hs

theorem IsPatchClosed.image [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {s : Set X} (hs : IsPatchClosed s) {f : X → Y} (hf : IsSpectralMap f) :
    IsPatchClosed (f '' s) :=
  @IsCompact.isClosed _ (constructibleTopology Y) t2Space_constructibleTopology _ <|
    @IsCompact.image _ _ (constructibleTopology X) (constructibleTopology Y) _ _
      hs.isCompact_patch (continuous_patch hf)

theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)

/-- Any compact set stable under generalization (e.g. a space of generalizations) is
patch-closed; this also works prespectrally. -/
theorem isPatchClosed_of_isCompact [PrespectralSpace X] {s : Set X} (hs : IsCompact s)
    (hh : StableUnderGeneralization s) : IsPatchClosed s := by
  refine isPatchClosed_iff.mpr fun x u hx hu => ?_
  obtain ⟨y, hy, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs u (le_principal_iff.mpr hu)
  exact hh (hx.specializes h) hy

theorem subbasis_of_specializes [SpectralSpace X] {B : Set (Set X)}
    (hB : ∀ s ∈ B, IsOpen s ∧ IsCompact s)
    (h : ∀ x y, (∀ s ∈ B, y ∈ s → x ∈ s) → x ⤳ y) :
    ‹TopologicalSpace X› = generateFrom B := by
  refine ext_nhds fun x => ?_
  rw [nhds_generateFrom]
  refine le_antisymm (le_iInf₂ fun s ⟨hx, hs⟩ => le_principal_iff.mpr ((hB s hs).1.mem_nhds hx))
    (le_iff_ultrafilter.mpr fun u hu => (isLimit_lim u).le_nhds.trans (h _ _ fun s hs hx => ?_))
  exact (isLimit_lim u (hB s hs).1 (hB s hs).2).mpr
    (le_principal_iff.mp ((le_iInf₂_iff.mp hu) s ⟨hx, hs⟩))

end AbcDConjecture.Transcendence.Spectral
