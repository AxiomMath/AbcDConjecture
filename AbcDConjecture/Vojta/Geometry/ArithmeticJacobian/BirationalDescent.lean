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
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.OpenBound
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sober

/-!
# Birational descent of the open truncated height bound

Over the isomorphism locus, points lift without changing their field of values. Uniform
bounds for the height discrepancy there and the counting discrepancy off the boundary
therefore allow the height inequality to descend after shrinking the open set.
-/

public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (pt)

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge

open Vojta.Geometry (isoLocus existsUnique_lift_of_range_subset_isoLocus)

private lemma lift_pt {X Y : Scheme.{0}} {E : Type} [Field E] {f : Y ⟶ X}
    (x : pt X E) (h : x.support ∈ isoLocus f) :
    ∃ y, AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt f y = x := by
  have hrange : Set.range x.hom ⊆ isoLocus f := by
    rintro _ ⟨p, rfl⟩
    have hs : x.hom p = x.support := congrArg x.hom (Subsingleton.elim _ _)
    exact hs.symm ▸ h
  obtain ⟨g, hg, -⟩ := existsUnique_lift_of_range_subset_isoLocus x.hom hrange
  exact ⟨⟨g⟩, pt.ext hg⟩

private lemma combine {x y d m n a c t q : ℝ} (lo : q ≤ y - x)
    (hi : y ≤ d + n + a + c) (cnt : |n - m| ≤ t) :
    x ≤ d + m + a + (c + t - q) := by
  linarith [(abs_le.mp cnt).2]

/-- Descend an open bound along a separated birational morphism. It suffices to have a uniform
lower bound for the height discrepancy over the isomorphism locus and a uniform bound for
the absolute counting discrepancy at points off the boundary. -/
theorem push_bound {k : Type} [Field k] [NumberField k] {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] {π : X ⟶ Spec (.of k)} {D : Set X}
    (hD : IsClosed D) (hne : (Dᶜ : Set X).Nonempty) (M : Vojta.CountingModel π)
    {f : Y ⟶ X} [IsSeparated f] (bir : Vojta.Birat f) (N : Vojta.CountingModel (f ≫ π))
    {hK hA : X → ℝ} {g : Y → ℝ}
    (hlo : ∃ q : ℝ, ∀ {E : Type} [Field E] [NumberField E] (y : pt Y E),
      f y.support ∈ isoLocus f → q ≤ g y.support - hK (f y.support))
    (hcnt : ∃ t : ℝ, ∀ {E : Type} [Field E] [NumberField E] (y : pt Y E),
      f y.support ∉ D → |countingValue N (f ⁻¹' D) y -
        countingValue M D (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt f y)| ≤ t)
    {r : ℕ} {ε : ℝ} (h : Bound N (f ⁻¹' D) g (fun z => hA (f z)) r ε) :
    Bound M D hK hA r ε := by
  obtain ⟨U, hU, -, c, hi⟩ := h
  obtain ⟨V, hV, hiso, hsub⟩ := bir.exists_dense_open_preimage_subset (U.isOpen.dense ⟨_, hU⟩)
  obtain ⟨q, lo⟩ := hlo
  obtain ⟨t, cnt⟩ := hcnt
  obtain ⟨z, hz⟩ := hV.nonempty
  obtain ⟨d, hd⟩ := hne
  refine ⟨V ⊓ ⟨Dᶜ, hD.isOpen_compl⟩,
    ⟨(genericPoint_specializes z).mem_open V.isOpen hz,
      (genericPoint_specializes d).mem_open hD.isOpen_compl hd⟩,
    fun _ hx => hx.2, c + t - q, ?_⟩
  intro E _ _ x hx hdeg
  obtain ⟨y, rfl⟩ := lift_pt x (hiso hx.1)
  rw [pt.support_pt] at hx ⊢
  exact combine (lo y (hiso hx.1)) (hi y (hsub hx.1) hdeg) (cnt y hx.2)

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge
