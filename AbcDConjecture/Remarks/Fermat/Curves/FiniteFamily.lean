/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Remarks.ClosedExceptionalLocus
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Geometry.Plane.CurveBig
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Geometry.Plane.Places.Projective
import AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Geometry.Plane.SurfaceGeneralType
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Geometry.Exceptional.GeometricFacts
import AbcDConjecture.Vojta.Noetherian
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.KrullDimension
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-! # Finite exceptional families on signed Fermat surfaces -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Remarks.Fermat

open Plane Vojta MvPolynomial
open scoped BigOperators

/-- On an integral projective surface, a proper closed exceptional union is a finite union of
integral curves that fail general type and have geometric genus at most one. -/
private theorem finite_curves_of_closed_exceptionalUnion {X : Scheme.{0}}
    [IsIntegral X] [IsNoetherian X] (π : X ⟶ Spec (.of qbar))
    [AbcDConjecture.AlgebraicGeometry.IsProjective π] (hdim : topologicalKrullDim X = 2)
    (hclosed : IsClosed (exceptionalUnion π ∅)) (hproper : exceptionalUnion π ∅ ≠ Set.univ) :
    ∃ (N : ℕ) (C : Fin N → Curve X),
      (∀ j, curveGenus π (C j) ≤ 1 ∧ ¬ GeneralType ((C j).i ≫ π) ∅) ∧
      exceptionalUnion π ∅ = ⋃ j, Set.range (C j).i := by
  classical
  let E := exceptionalUnion π ∅
  obtain ⟨S, hS, hSclosed, hSirred, hES⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hclosed
  have hcurve (Z : S) : ∃ C : Curve X, (curveGenus π C ≤ 1 ∧ ¬ GeneralType (C.i ≫ π) ∅) ∧
      (Z : Set X) ⊆ Set.range C.i ∧ Set.range C.i ⊆ E := by
    obtain ⟨η, hη⟩ := QuasiSober.sober (hSirred Z Z.property) (hSclosed Z Z.property)
    have hmem : η ∈ exceptionalUnion π ∅ := by
      rw [hES]
      exact Set.mem_sUnion_of_mem hη.mem Z.property
    simp only [exceptionalUnion, Set.empty_union, Set.preimage_empty] at hmem
    obtain ⟨Y, i, ⟨hY, hi, hpos⟩, hn, hnot, hηi⟩ := hmem
    have hsub : Set.range i ⊆ E := by
      intro y hy
      exact Or.inr ⟨Y, i, ⟨hY, hi, hpos⟩, hn, hnot, hy⟩
    have hiproper : Set.range i ≠ Set.univ := fun h ↦
      hproper (Set.eq_univ_of_univ_subset (h ▸ hsub))
    have hdlt : topologicalKrullDim Y < (2 : ℕ) :=
      dim_lt_of_proper_closed hi.isClosedEmbedding hiproper hdim
    have hd : topologicalKrullDim Y = 1 := le_antisymm
      (ENat.WithBot.lt_add_one_iff.mp hdlt)
      ((WithBot.one_le_iff_pos _).mpr hpos)
    let : IsIntegral Y := hY
    let : IsClosedImmersion i := hi
    let C : Curve X := ⟨Y, hY, hd, i, hi⟩
    refine ⟨C, ⟨?_, hnot⟩, (hη.mem_closed_set_iff hi.isClosedEmbedding.isClosed_range).mp hηi, hsub⟩
    by_contra! hg
    apply hnot
    exact curve_general_type (i ≫ π)
      (AbcDConjecture.AlgebraicGeometry.IsProjective.comp_isClosedImmersion
        (f := i) (g := π)).embedding hd (Nat.succ_le_of_lt hg)
  choose C hg hcover hwithin using hcurve
  let : Finite S := hS
  let e := Finite.equivFin S
  refine ⟨Nat.card S, C ∘ e.symm, fun j ↦ hg (e.symm j), Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rw [hES] at hy
    obtain ⟨Z, hZS, hyZ⟩ := Set.mem_sUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨e ⟨Z, hZS⟩, ?_⟩
    change y ∈ Set.range (C (e.symm (e ⟨Z, hZS⟩))).i
    rw [Equiv.symm_apply_apply]
    exact hcover ⟨Z, hZS⟩ hyZ
  · intro y hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    exact hwithin (e.symm j) hj

private theorem rational_comm {X : Scheme.{0}} {π : X ⟶ Spec (.of ℚ)} (p : Pt π ℚ) :
    (Spec.algebraMap ℚ qbar ≫ p.val) ≫ π = 𝟙 _ ≫ Spec.algebraMap ℚ qbar := by
  rw [Category.assoc, p.property, Category.id_comp]
  change _ ≫ Spec.map (𝟙 _) = _
  rw [Spec.map_id, Category.comp_id]

/-- The canonical geometric lift of a rational point to the base change to `qbar`. -/
noncomputable def geometricRationalPoint {X Y : Scheme.{0}}
    {π : X ⟶ Spec (.of ℚ)} {ρ : Y ⟶ Spec (.of qbar)} {g : Y ⟶ X}
    (sq : IsPullback g ρ π (Spec.algebraMap ℚ qbar)) (p : Pt π ℚ) : Y :=
  sq.lift (Spec.algebraMap ℚ qbar ≫ p.val) (𝟙 _) (rational_comm p) (IsLocalRing.closedPoint qbar)

/-- Under strong Bombieri–Lang finiteness and closedness, the rational points of a signed
Fermat surface of degree at least five are covered, apart from a finite set, by finitely many
curves of genus at most one on the geometric surface. Every chosen curve fails general type. -/
theorem finite_exceptional_curve_family (hE : StrongBombieriLangWithClosedExceptionalLocus)
    (n : ℕ) (hn : 5 ≤ n) (ε : Fin 4 → ℤˣ) :
    let a := fun i ↦ Units.map (Int.castRingHom ℚ).toMonoidHom (ε i)
    let b := fun i ↦ Units.map (algebraMap ℚ qbar).toMonoidHom (a i)
    let π := signedSurfaceToSpec n a
    let ρ := signedSurfaceToSpec n b
    ∃ (g : signedSurface n b ⟶ signedSurface n a)
      (sq : IsPullback g ρ π (Spec.algebraMap ℚ qbar))
      (N : ℕ) (C : Fin N → Curve (signedSurface n b)),
      (∀ j, curveGenus ρ (C j) ≤ 1 ∧ ¬ GeneralType ((C j).i ≫ ρ) ∅) ∧
      exceptionalUnion ρ ∅ = ⋃ j, Set.range (C j).i ∧
      {p : Pt π ℚ | geometricRationalPoint sq p ∉ ⋃ j, Set.range (C j).i}.Finite := by
  classical
  intro a b π ρ
  have hn0 : 0 < n := by omega
  obtain ⟨_, hproj, hi, _⟩ := surface_smooth n hn0 a
  obtain ⟨_, hproj', hi', hd⟩ := surface_smooth n hn0 b
  let : GeometricallyIntegral π := hi
  let : GeometricallyIntegral ρ := hi'
  let : IsIntegral (signedSurface n a) := GeometricallyIntegral.isIntegral_of_subsingleton π
  let : IsIntegral (signedSurface n b) := GeometricallyIntegral.isIntegral_of_subsingleton ρ
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π := ⟨hproj⟩
  let : AbcDConjecture.AlgebraicGeometry.IsProjective ρ := ⟨hproj'⟩
  let : IsProper ρ := isProper_of_vojta_projective hproj'
  let : IsNoetherian (signedSurface n b) := isNoetherian_of_finiteType ρ
  have hp := surface_general_type n hn a
  obtain ⟨hclosed, hproper₀⟩ := hE.2 π hproj hp
  have hne : (∅ : Set (signedSurface n a)) ≠ Set.univ := Set.empty_ne_univ
  obtain ⟨_, _, hchart⟩ := surface_charts n hn0 a
  obtain ⟨⟨g, sq, _, _⟩, _⟩ := hchart qbar
  have hgeom : g ⁻¹' exceptionalLocus π ∅ = exceptionalUnion ρ ∅ := by
    simpa only [Set.preimage_empty] using
      Vojta.Comparison.preimage_exceptionalLocus_eq_exceptionalUnion isClosed_empty hne hp sq
  have hproper : exceptionalUnion ρ ∅ ≠ Set.univ := by
    let : Surjective (Spec.algebraMap ℚ qbar) :=
      ⟨fun x ↦ ⟨IsLocalRing.closedPoint qbar, Subsingleton.elim _ _⟩⟩
    let : Surjective g := MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
    intro hu
    apply hproper₀
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, rfl⟩ := g.surjective x
    change y ∈ g ⁻¹' exceptionalLocus π ∅
    rw [hgeom, hu]
    exact Set.mem_univ y
  obtain ⟨N, C, hg, hC⟩ := finite_curves_of_closed_exceptionalUnion ρ hd
    (hgeom ▸ hclosed.preimage g.continuous) hproper
  refine ⟨g, sq, N, C, hg, hC, ?_⟩
  have hfinite := (hE.1 (IntermediateField.fg_top ℚ ℚ) π hproj ∅ isClosed_empty hne hp
    (K' := ℚ) (IntermediateField.fg_top ℚ ℚ)).1 rfl
  apply (hfinite.preimage Subtype.val_injective.injOn).subset
  intro p hpgood
  refine ⟨p.property, ?_⟩
  rintro _ ⟨x, rfl⟩ hx
  apply hpgood
  rw [← hC, ← hgeom]
  change (sq.lift (Spec.algebraMap ℚ qbar ≫ p.val) (𝟙 _) (rational_comm p) ≫ g)
    (IsLocalRing.closedPoint qbar) ∈ exceptionalLocus π ∅
  rw [sq.lift_fst]
  change p.val (Spec.algebraMap ℚ qbar (IsLocalRing.closedPoint qbar)) ∈ exceptionalLocus π ∅
  rwa [← Subsingleton.elim x (Spec.algebraMap ℚ qbar (IsLocalRing.closedPoint qbar))]

/-- Rational projective solutions of the signed surface equation. -/
abbrev RationalFermatPoint (n : ℕ) (ε : Fin 4 → ℤˣ) :=
  {p : Projectivization ℚ (Fin 4 → ℚ) //
    ∃ (v : Fin 4 → ℚ) (hv : v ≠ 0), Projectivization.mk ℚ v hv = p ∧
      ∑ i, ((ε i : ℤ) : ℚ) * v i ^ n = 0}

/-- Only finitely many rational projective solutions lie outside the union of a
finite family of integral curves of geometric genus at most one. The coordinate identification
with scheme points respects the vanishing of every homogeneous equation. -/
theorem finite_exceptional_projective_curve_family
    (hE : StrongBombieriLangWithClosedExceptionalLocus) (n : ℕ) (hn : 5 ≤ n) (ε : Fin 4 → ℤˣ) :
    let a := fun i ↦ Units.map (Int.castRingHom ℚ).toMonoidHom (ε i)
    let b := fun i ↦ Units.map (algebraMap ℚ qbar).toMonoidHom (a i)
    let π := signedSurfaceToSpec n a
    let ρ := signedSurfaceToSpec n b
    ∃ (g : signedSurface n b ⟶ signedSurface n a)
      (sq : IsPullback g ρ π (Spec.algebraMap ℚ qbar))
      (e : Pt π ℚ ≃ RationalFermatPoint n ε)
      (N : ℕ) (C : Fin N → Curve (signedSurface n b)),
      (∀ j, curveGenus ρ (C j) ≤ 1 ∧ ¬ GeneralType ((C j).i ≫ ρ) ∅) ∧
      exceptionalUnion ρ ∅ = ⋃ j, Set.range (C j).i ∧
      (∀ (P : Pt π ℚ) (v : Fin 4 → ℚ) (hv : v ≠ 0),
        Projectivization.mk ℚ v hv = (e P).val →
        ∀ (f : MvPolynomial (Fin 4) ℚ) (d : ℕ), f.IsHomogeneous d →
          (Set.range P.val ⊆ surfaceZeroLocus n a f ↔ aeval v f = 0)) ∧
      {p : RationalFermatPoint n ε |
        geometricRationalPoint sq (e.symm p) ∉ ⋃ j, Set.range (C j).i}.Finite := by
  intro a b π ρ
  obtain ⟨g, sq, N, C, hg, hC, hfinite⟩ := finite_exceptional_curve_family hE n hn ε
  obtain ⟨_, _, hchart⟩ := surface_charts n (by omega) a
  obtain ⟨_, e, he⟩ := hchart ℚ
  have hcoeff (i : Fin 4) : algebraMap ℚ ℚ (a i : ℚ) = ((ε i : ℤ) : ℚ) := by
    simp [a]
  let E : Pt π ℚ ≃ RationalFermatPoint n ε :=
    e.trans (Equiv.subtypeEquivRight fun _ ↦ by simp only [hcoeff])
  refine ⟨g, sq, E, N, C, hg, hC, ?_, hfinite.preimage E.symm.injective.injOn⟩
  intro P v hv hP f d hf
  exact (he P v hv hP).1 f d hf

end AbcDConjecture.Remarks.Fermat
