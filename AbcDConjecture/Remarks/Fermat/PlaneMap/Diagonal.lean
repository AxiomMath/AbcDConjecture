/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Dimension
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Integral
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Model
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Smooth
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Remarks.Fermat.PlaneMap.FiniteCurve
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.Order.KrullDimension
import Mathlib.Topology.Sober

/-! # Factorization through the diagonal plane curve -/

public section

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Remarks.Fermat

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "ℙ₂[" K "]" => Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K)

variable {K : Type u} [Field K] {k : ℕ} {a : Fin 3 → Kˣ}

private theorem diagonalCurve_ker_le {Y : Scheme.{u}} [IsReduced Y]
    (f : Y ⟶ ℙ₂[K])
    (hf : Set.range f ⊆ diagonalZeroLocus k a) :
    (diagonalCurveι k a).ker ≤ f.ker := by
  rw [← Scheme.IdealSheafData.map_bot f, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff,
    ← Scheme.IdealSheafData.support_eq_top_iff, Scheme.IdealSheafData.support_comap]
  refine top_unique fun y _ ↦ ?_
  change f y ∈ (diagonalCurveι k a).ker.support
  apply (diagonalCurveι k a).range_subset_ker_support
  rw [range_diagonalCurveι]
  exact hf ⟨y, rfl⟩

/-- A morphism from a reduced scheme whose image satisfies the homogeneous equation factors
through the actual diagonal hypersurface. -/
def diagonalCurveLift {Y : Scheme.{u}} [IsReduced Y] (f : Y ⟶ ℙ₂[K])
    (hf : Set.range f ⊆ diagonalZeroLocus k a) : Y ⟶ diagonalCurve k a :=
  IsClosedImmersion.lift (diagonalCurveι k a) f (diagonalCurve_ker_le f hf)

/-- The lifted morphism followed by the inclusion is the original plane morphism. -/
@[reassoc, simp] theorem diagonalCurveLift_fac {Y : Scheme.{u}} [IsReduced Y]
    (f : Y ⟶ ℙ₂[K])
    (hf : Set.range f ⊆ diagonalZeroLocus k a) :
    diagonalCurveLift f hf ≫ diagonalCurveι k a = f := IsClosedImmersion.lift_fac ..

private theorem diagonal_zeroLocus_of_genericPoint {Y : Scheme.{u}} [IrreducibleSpace Y]
    (f : Y ⟶ ℙ₂[K])
    (hf : f (genericPoint Y) ∈ diagonalZeroLocus k a) :
    Set.range f ⊆ diagonalZeroLocus k a := by
  rintro _ ⟨y, rfl⟩
  have hZ : IsClosed (diagonalZeroLocus k a) := by
    rw [← range_diagonalCurveι]
    exact (diagonalCurveι k a).isClosedEmbedding.isClosed_range
  have hclosed := hZ.preimage f.continuous
  have hg := genericPoint_spec Y
  have hs : closure ({genericPoint Y} : Set Y) ⊆ f ⁻¹' diagonalZeroLocus k a :=
    closure_minimal (Set.singleton_subset_iff.mpr hf) hclosed
  rw [hg] at hs
  exact hs (Set.mem_univ y)

/-- For an integral source, it suffices to check the homogeneous equation at its generic point. -/
def diagonalCurveLiftGeneric {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ ℙ₂[K])
    (hf : f (genericPoint Y) ∈ diagonalZeroLocus k a) : Y ⟶ diagonalCurve k a :=
  diagonalCurveLift f (diagonal_zeroLocus_of_genericPoint f hf)

/-- The generic-point lift still factors the original morphism on the entire source. -/
@[reassoc, simp] theorem diagonalCurveLiftGeneric_fac {Y : Scheme.{u}} [IsIntegral Y]
    (f : Y ⟶ ℙ₂[K])
    (hf : f (genericPoint Y) ∈ diagonalZeroLocus k a) :
    diagonalCurveLiftGeneric f hf ≫ diagonalCurveι k a = f := diagonalCurveLift_fac ..

/-- The lift preserves the structural morphism induced by the original map to the plane. -/
@[reassoc, simp] theorem diagonalCurveLiftGeneric_toSpec {K : Type} [Field K] {k : ℕ}
    {a : Fin 3 → Kˣ} {Y : Scheme} [IsIntegral Y] (f : Y ⟶ ℙ₂[K])
    (hf : f (genericPoint Y) ∈ diagonalZeroLocus k a) :
    diagonalCurveLiftGeneric f hf ≫ diagonalCurveToSpec k a = f ≫ Threshold.projection K 3 :=
  diagonalCurveLiftGeneric_fac_assoc f hf _

section Projective

/-- A diagonal plane hypersurface is projective by its closed embedding in the plane. -/
theorem diagonalCurve_projective {K : Type} [Field K] (k : ℕ) (a : Fin 3 → Kˣ) :
    Vojta.Projective (diagonalCurveToSpec k a) := by
  obtain ⟨ι, hι, g, hg⟩ := Threshold.model_projective K 3
  refine ⟨ι, hι, diagonalCurveι k a ≫ g, ?_⟩
  have he : prod.lift (diagonalCurveToSpec k a) (diagonalCurveι k a ≫ g) =
      diagonalCurveι k a ≫ prod.lift (Threshold.projection K 3) g := by
    apply prod.hom_ext <;> simp [diagonalCurveToSpec]
  rw [he]
  infer_instance

instance diagonalCurve_isProjective {K : Type} [Field K] (k : ℕ) (a : Fin 3 → Kˣ) :
    AbcDConjecture.AlgebraicGeometry.IsProjective (diagonalCurveToSpec k a) :=
  ⟨diagonalCurve_projective k a⟩

/-- In characteristic zero a three-term diagonal equation of positive degree cuts out a smooth
integral projective curve, with dimension one and defining equation of degree `k`. -/
theorem diagonalCurve_properties {K : Type}
    [Field K] [CharZero K] (k : ℕ) (hk : 0 < k)
    (a : Fin 3 → Kˣ) : Smooth (diagonalCurveToSpec k a) ∧ IsIntegral (diagonalCurve k a) ∧
    Vojta.Projective (diagonalCurveToSpec k a) ∧ topologicalKrullDim (diagonalCurve k a) = 1 ∧
    (diagonalPolynomial k a).totalDegree = k :=
  ⟨diagonalCurve_smooth k a hk, diagonalCurve_isIntegral k hk a, diagonalCurve_projective k a,
    diagonalCurve_dimension k hk a, diagonalPolynomial_totalDegree k hk a⟩

end Projective

end AbcDConjecture.Remarks.Fermat
