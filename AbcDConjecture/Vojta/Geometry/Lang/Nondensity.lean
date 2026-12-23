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
public import AbcDConjecture.Vojta.Geometry.Lang.AdmissibleSets
public import AbcDConjecture.Vojta.Geometry.Lang.FinitenessCriterion
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Lang.Subvarieties
import AbcDConjecture.Vojta.Geometry.NoetherianInduction
import AbcDConjecture.Vojta.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push
import Mathlib.Topology.Closure
import Mathlib.Topology.NoetherianSpace

/-!
# Reduction to nondensity

An infinite set of points in a Noetherian scheme restricts to an integral closed subscheme
on which it meets every nonempty open in infinitely many points.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- The underlying point of a morphism from the spectrum of a field. -/
noncomputable def val (x : Sp K ⟶ X) : X := x (IsLocalRing.closedPoint K)

private lemma lift_of_range_subset {T W : Scheme.{0}} [IsReduced T]
    (x : T ⟶ X) (k : W ⟶ X) [IsClosedImmersion k] (h : Set.range x ⊆ Set.range k) :
    ∃ y : T ⟶ W, y ≫ k = x := by
  have : Surjective (pullback.fst x k) := ⟨fun t => by
    rw [← Set.mem_range, Scheme.Pullback.range_fst]
    exact h (Set.mem_range_self t)⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.fst x k)
  exact ⟨inv (pullback.fst x k) ≫ pullback.snd x k, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- Rational points over the same base field are determined by their underlying point. -/
lemma val_inj (p : X ⟶ Sp K)
    {x y : Sp K ⟶ X} (xp : x ≫ p = 𝟙 _) (yp : y ≫ p = 𝟙 _) (h : val x = val y) :
    x = y := by
  have : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id p y yp
  obtain ⟨a, ha⟩ := lift_of_range_subset x y (by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact ⟨IsLocalRing.closedPoint K, h.symm⟩)
  have : a = 𝟙 _ := calc
    a = a ≫ (y ≫ p) := by rw [yp, Category.comp_id]
    _ = 𝟙 _ := by rw [← Category.assoc, ha, xp]
  rw [← ha, this, Category.id_comp]

/-- An infinite set in a Noetherian scheme has infinite intersection with every nonempty open
of some integral closed subscheme. -/
lemma dense_subvariety [NoetherianSpace X] {S : Set X} (hs : S.Infinite) :
    ∃ (W : Scheme.{0}) (k : W ⟶ X), IsIntegral W ∧ IsClosedImmersion k ∧
      ∀ C, IsClosed C → C ≠ Set.univ → Set.Infinite (k ⁻¹' S \ C) := by
  classical
  by_contra! hn
  obtain ⟨_, _, h, t, ht⟩ := globalize ∅ (fun x (t : Finset X) => x ∈ S → x ∈ t)
    (fun _ _ _ e h hx => Finset.mem_of_subset e (h hx)) (by
      intro W _ k _ _
      obtain ⟨C, hc, ne, fin⟩ := hn W k ‹_› ‹_›
      refine ⟨C, hc, ne, (fin.image k).toFinset, ?_⟩
      exact fun y hy hs => (Set.Finite.mem_toFinset _).mpr ⟨y, ⟨hs, hy⟩, rfl⟩)
  exact hs (t.finite_toSet.subset (fun x => ht x fun e => h e))

/-- A counterexample after the nondensity reduction: an admissible family outside the geometric
exception meets every nonempty open of a positive-dimensional pair in infinitely many points. -/
def Problem (K : Type) [Field K] : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Sp K) (_ : Projective p)
    (_ : GeometricallyIntegral p) (_ : Nontrivial X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair p D)
    (P : Set (Sp K ⟶ X)),
    Admissible p D P ∧
    (∀ x ∈ P, ∀ z, x z ∉ exceptionalLocus p D) ∧
    ∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → Set.Infinite {x ∈ P | val x ∉ Z}

/-- Nondensity on geometrically integral pairs suffices for finiteness on arbitrary projective
schemes. The geometric input is that dense rational points on an integral projective scheme
imply geometric integrality. -/
theorem reduce_to_nondensity
    (geom : ∀ {W : Scheme.{0}} [IsIntegral W] (q : W ⟶ Sp K), Projective q →
      Dense {z : W | ∃ x : Sp K ⟶ W, x ≫ q = 𝟙 _ ∧ z ∈ Set.range x} →
      GeometricallyIntegral q)
    (step : ¬ Problem K) : Finiteness K := by
  intro X p hp D hD P hP good
  by_contra inf
  have : IsProjective p := (Comparison.projective_iff p).mp hp
  have : IsProper p := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper p
  have : IsNoetherian X := isNoetherian_of_finiteType p
  have val_inf : (val '' P).Infinite :=
    Set.Infinite.image (fun x hx y hy => val_inj p (hP.rational x hx) (hP.rational y hy)) inf
  obtain ⟨W, k, _, _, hw⟩ := dense_subvariety val_inf
  have proj : Projective (k ≫ p) := (Comparison.projective_iff _).mpr
    (AbcDConjecture.AlgebraicGeometry.IsProjective.comp_isClosedImmersion k p)
  let P' : Set (Sp K ⟶ W) := {x | x ≫ k ∈ P}
  have hP' : Admissible (k ≫ p) (k ⁻¹' D) P' := hP.restrict k
  have good' (y) (hy : y ∈ P') (z) : y z ∉ exceptionalLocus (k ≫ p) (k ⁻¹' D) :=
    fun e => good (y ≫ k) hy z (exceptional_mono p D k e)
  have many (C : Set W) (hc : IsClosed C) (ne : C ≠ Set.univ) :
      Set.Infinite {y ∈ P' | val y ∉ C} := by
    intro f
    refine hw C hc ne ((f.image val).subset ?_)
    rintro w ⟨⟨x, hx, e⟩, hn⟩
    obtain ⟨y, rfl⟩ := lift_of_range_subset x k (by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact ⟨w, e.symm⟩)
    have : val y = w := k.isClosedEmbedding.injective e
    subst w
    exact ⟨y, ⟨hx, hn⟩, rfl⟩
  have : Nontrivial W := by
    by_contra! h
    exact hw ∅ isClosed_empty Set.empty_ne_univ (Set.toFinite _)
  have geom' : GeometricallyIntegral (k ≫ p) := by
    apply geom _ proj
    rw [dense_iff_closure_eq]
    by_contra ne
    obtain ⟨y, hy, hn⟩ := (many _ isClosed_closure ne).nonempty
    exact hn (subset_closure (show ∃ _, _ from ⟨y, hP'.rational y hy, _, rfl⟩))
  obtain ⟨x, hx, _⟩ := (many ∅ isClosed_empty Set.empty_ne_univ).nonempty
  obtain ⟨nd, gt⟩ := general_of_notMem_exceptional _ _ (good' x hx (IsLocalRing.closedPoint K))
  exact step ⟨W, k ≫ p, proj, geom', ‹Nontrivial W›, _, hD.preimage k.continuous, nd, gt,
    P', hP', good', many⟩

/-- The number-field finiteness input rules out the reduced counterexample over a number field. -/
theorem number_field [NumberField K] (nf : NumberFieldFiniteness) : ¬ Problem K := by
  rintro ⟨Y, p, hp, _, _, D, hd, nd, gt, P, hP, good, many⟩
  exact many ∅ isClosed_empty Set.empty_ne_univ
    ((nf p hp hd nd gt hP good).subset fun _ hx => hx.1)

end AbcDConjecture.Vojta.Geometry.Lang
