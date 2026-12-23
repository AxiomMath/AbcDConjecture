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
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sets.Closeds

/-!
# Pure dimension on smooth schemes

Clopen induction, smooth relative dimension, and the existence of zeros of very ample
sections, independently of the inequalities for restriction to a hypersurface.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open CategoryTheory _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.Transcendence (LineBundle)
open AbcDConjecture.Transcendence.LineBundle
open TopologicalSpace

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- Induction on nonempty schemes, splitting clopens. -/
theorem clopen_induction [Nonempty X] [NoetherianSpace X]
    (P : Scheme.{0} → Prop)
    (base : ∀ (T : Scheme.{0}) [ConnectedSpace T], P T)
    (split : ∀ {T Y Z : Scheme.{0}} [Nonempty T] [Nonempty Y] [Nonempty Z]
      (j : Y ⟶ T) [IsClosedImmersion j] [IsOpenImmersion j]
      (i : Z ⟶ T) [IsClosedImmersion i] [IsOpenImmersion i],
      Set.range i = (Set.range j)ᶜ → P Y → P Z → P T) :
    P X := by
  suffices h : ∀ C : Closeds X, ∀ (T : Scheme.{0}) [Nonempty T]
      (f : T ⟶ X) [IsClosedImmersion f], Set.range f = C → P T from
    h ⟨_, (IsClosedImmersion.isClosedEmbedding (𝟙 X)).isClosed_range⟩ X (𝟙 X) rfl
  intro C
  induction C using (wellFounded_lt (α := Closeds X)).induction with
  | h C ih =>
    intro T _ f _ hf
    by_cases ht : PreconnectedSpace T
    · have : ConnectedSpace T := ⟨inferInstance⟩
      exact base T
    rw [preconnectedSpace_iff_clopen] at ht
    push Not at ht
    obtain ⟨u, hu, hne, hne'⟩ := ht
    let U : T.Opens := ⟨u, hu.isOpen⟩
    let V : T.Opens := ⟨uᶜ, hu.compl.isOpen⟩
    have : IsClosedImmersion U.ι :=
      ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hu.isClosed⟩⟩
    have : IsClosedImmersion V.ι :=
      ⟨⟨V.ι.isOpenEmbedding.isEmbedding, V.range_ι.symm ▸ hu.compl.isClosed⟩⟩
    have : Nonempty (U : Scheme) := Set.nonempty_coe_sort.mpr hne
    have : Nonempty (V : Scheme) := Set.nonempty_coe_sort.mpr (Set.nonempty_compl.mpr hne')
    have step {Y : Scheme.{0}} [Nonempty Y] (j : Y ⟶ T) [IsClosedImmersion j]
        (hj : Set.range j ≠ Set.univ) : P Y := by
      refine ih ⟨_, (j ≫ f).isClosedEmbedding.isClosed_range⟩ ?_ Y (j ≫ f) rfl
      rw [lt_iff_le_not_ge]
      change Set.range (j ≫ f) ⊂ (C : Set X)
      rw [← hf]
      constructor
      · rintro _ ⟨y, rfl⟩
        exact ⟨j y, rfl⟩
      · intro h
        refine hj (Set.eq_univ_of_forall fun t => ?_)
        obtain ⟨y, hy⟩ := h (Set.mem_range_self t)
        exact ⟨y, f.isClosedEmbedding.injective hy⟩
    exact split U.ι V.ι (by rw [U.range_ι, V.range_ι]; rfl)
      (step U.ι (by rw [U.range_ι]; exact hne'))
      (step V.ι (by rw [V.range_ι]; exact mt Set.compl_univ_iff.mp hne.ne_empty))

variable {π : X ⟶ Sp k} {d : ℕ}

/-- Pure dimension for a smooth variety. -/
def Pure (π : X ⟶ Sp k) (d : ℕ) : Prop :=
  ∀ x, rdim π x = d

/-- A connected smooth scheme over a field has constant relative dimension. -/
theorem exists_pure [ConnectedSpace X] (π : X ⟶ Sp k) [Smooth π] :
    ∃ d, Pure π d :=
  ⟨rdim π (Classical.ofNonempty : X), fun x =>
    Nat.cast_injective ((rdim_eq_dim π x).trans (rdim_eq_dim π _).symm)⟩

/-- On a nonempty smooth scheme of pure dimension, that dimension is the Krull dimension. -/
theorem Pure.dim [Nonempty X] [Smooth π] (hp : Pure π d) :
    topologicalKrullDim X = d := by
  rw [dim_eq_iSup_rdim π]
  unfold Pure at hp
  simp only [hp, iSup_const]

/-- Restriction along an open immersion preserves pure relative dimension. -/
theorem Pure.pull [Smooth π] (hp : Pure π d) (j : Y ⟶ X) [IsOpenImmersion j] :
    Pure (j ≫ π) d := by
  intro y
  rw [rdim_comp, rdim_of_etale, hp (j y), zero_add]

/-- A positive-dimensional scheme has more than one point. -/
theorem nontrivial_of_dim (h : 0 < topologicalKrullDim X) : Nontrivial X :=
  (subsingleton_or_nontrivial X).resolve_left fun _ =>
    h.not_ge (topologicalKrullDim_zero_of_discreteTopology _)

variable [IsProjective π] {A : Line X}

/-- A very ample line bundle on a projective scheme over a field is ample. -/
theorem ample_of_very (ha : A.IsVeryAmple π) : A.IsAmple :=
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  ha.isAmple

/-- No section of a very ample bundle on a positive-dimensional integral projective variety
can be everywhere nonvanishing. -/
theorem exists_zero [IsIntegral X] [Nontrivial X] (ha : A.IsVeryAmple π)
    {s : Raw X} (hs : A.Reg s) : ∃ x, ¬ IsUnit (s x) := by
  have := IsProjective.isProper π
  by_contra! h
  obtain ⟨u, rfl⟩ := (Pi.isUnit_iff.mpr h : IsUnit s)
  have e : LineBundle.Isomorphic 1 A := ⟨u, (mul_one _).trans hs.eq_principalLine.symm⟩
  exact not_big_one π (e.big_iff.mpr (ample_of_very ha).big)

end AbcDConjecture.Vojta.Geometry.Numerical
