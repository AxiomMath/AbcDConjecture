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
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.FermatLines
import AbcDConjecture.Geometry.Plane.CurveBig
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Geometry.Plane.Places.FieldOne
import AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Geometry.Plane.SurfaceGeneralType
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Vojta.Geometry.Exceptional.GeometricFacts
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.KrullDimension
import Mathlib.Order.RelSeries
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sober

/-! # The geometric exceptional union on a signed surface -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta.Unbounded.Four
open scoped BigOperators

namespace AbcDConjecture.Plane

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every point in the union of subvarieties failing general type belongs to a pair's
cancellation locus, including all specializations of those subvarieties' generic points. -/
theorem surface_exception (n : ℕ) (hn : 9 ≤ n)
    (e : Fin 4 → ℤˣ) :
    let a := fun i ↦ Units.map (Int.castRingHom qbar).toMonoidHom (e i)
    Vojta.exceptionalUnion (signedSurfaceToSpec n a) ∅ ⊆
      ⋃ (i : Fin 4) (j : Fin 4) (_ : i < j), surfaceZeroLocus n a
        (C (a i : qbar) * X i ^ n + C (a j : qbar) * X j ^ n) := by
  classical
  intro a
  let π := signedSurfaceToSpec n a
  obtain ⟨hsm, hp, hgi, hdim⟩ := surface_smooth n (by omega) a
  let _ : Smooth π := hsm
  let _ : GeometricallyIntegral π := hgi
  let _ : AbcDConjecture.AlgebraicGeometry.IsProjective π := ⟨hp⟩
  let _ : IsIntegral (signedSurface n a) := GeometricallyIntegral.isIntegral_of_subsingleton π
  have hGT : Vojta.GeneralType π ∅ :=
    (Vojta.Comparison.pair_iff_generalType isClosed_empty Set.empty_ne_univ).mp
      (surface_general_type n (by omega) a)
  simp only [Vojta.exceptionalUnion, Set.empty_union, Set.preimage_empty]
  rintro _ ⟨Y, i, ⟨hY, hi, hpos⟩, _, hnot, ⟨y, rfl⟩⟩
  -- A closed immersion onto the reduced surface would be an isomorphism.
  have hproper : Set.range i ≠ Set.univ := by
    intro he
    let _ : Surjective i := ⟨Set.range_eq_univ.mp he⟩
    let _ : IsIso i := isIso_of_isClosedImmersion_of_surjective i
    exact hnot (generalType_comp_iso i π hGT)
  have hd : topologicalKrullDim Y = 1 := le_antisymm
    (ENat.WithBot.lt_add_one_iff.mp
      (dim_lt_of_proper_closed hi.isClosedEmbedding hproper (d := 2) hdim))
    ((WithBot.one_le_iff_pos _).mpr hpos)
  let φ := i ≫ π
  let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  let F := Y.functionField
  let _ : Algebra qbar (F : Type) :=
    ((Scheme.ΓSpecIso (.of qbar)).inv ≫ φ.appTop ≫ Y.germToFunctionField ⊤).hom.toAlgebra
  have hpφ : Vojta.Projective φ :=
    (AbcDConjecture.AlgebraicGeometry.IsProjective.comp_isClosedImmersion
      (f := i) (g := π)).embedding
  let _ : IsCurve qbar (F : Type) := isCurve_of_projective_dim_one φ hpφ hd
  have hg : genus qbar (F : Type) ≤ 1 := by
    by_contra! hh
    exact hnot (curve_general_type φ hpφ hd (Nat.succ_le_of_lt hh))
  let P : Vojta.Pt π (F : Type) := ⟨Y.fromSpecStalk (genericPoint Y) ≫ i, by
    rw [Category.assoc]
    exact generic_to_base φ⟩
  obtain ⟨charts, _, hcharts⟩ := surface_charts n (by omega) a
  obtain ⟨_, E, heval⟩ := hcharts (F : Type)
  obtain ⟨v, hv, hvP, hsum⟩ := (E P).property
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨h, hcoords, hfac⟩ := (heval P v hv hvP).2 j₀ hj₀
  have hgen := generic_ratios_generate i (charts j₀) h hfac v hcoords
  have hcoef (j : Fin 4) : algebraMap qbar (F : Type) (a j : qbar) = ((e j : ℤ) : F) := by
    simp [a]
  obtain ⟨_, r, s, hrs, hcan⟩ :=
    finrank_eq_two_and_exists_cancel_of_genus_le_one n hn e (F : Type) v j₀ hj₀ hgen hg
    (by simpa only [hcoef] using hsum)
  have hpair (r s : Fin 4) (hrs : r < s)
      (hc : ((e r : ℤ) : F) * v r ^ n + ((e s : ℤ) : F) * v s ^ n = 0) :
      i y ∈ ⋃ (i : Fin 4) (j : Fin 4) (_ : i < j), surfaceZeroLocus n a
        (C (a i : qbar) * X i ^ n + C (a j : qbar) * X j ^ n) := by
    let f : MvPolynomial (Fin 4) qbar := C (a r : qbar) * X r ^ n + C (a s : qbar) * X s ^ n
    have hf : f.IsHomogeneous n :=
      (isHomogeneous_C_mul_X_pow _ _ _).add (isHomogeneous_C_mul_X_pow _ _ _)
    have hval : aeval v f = 0 := by
      simpa [f, hcoef] using hc
    have hrange := ((heval P v hv hvP).1 f n hf).mpr hval
    have hη : i (genericPoint Y) ∈ surfaceZeroLocus n a f := by
      have hh := hrange (Set.mem_range_self (IsLocalRing.closedPoint F))
      change i (Y.fromSpecStalk (genericPoint Y) (IsLocalRing.closedPoint _)) ∈ _ at hh
      rwa [Scheme.fromSpecStalk_closedPoint] at hh
    -- Every point of the integral curve is a specialization of its generic point.
    have hclosed := isClosed_surfaceZeroLocus f (n := n) (a := a)
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hrs,
      ((genericPoint_spec Y).specializes (Set.mem_univ y)).mem_closed
        (hclosed.preimage i.continuous) hη⟩⟩⟩
  exact (lt_or_gt_of_ne hrs).elim (fun ht ↦ hpair r s ht hcan)
    (fun ht ↦ hpair s r ht (by simpa only [add_comm] using hcan))

end AbcDConjecture.Plane
