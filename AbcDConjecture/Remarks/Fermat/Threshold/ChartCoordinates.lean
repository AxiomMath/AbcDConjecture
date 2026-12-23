/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Adjunction.ChartRatios
public import AbcDConjecture.Geometry.Threshold.ReferenceCharts
public import AbcDConjecture.Geometry.Threshold.ReferencePresentation
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import AbcDConjecture.Geometry.Plane.Surface
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-! # Restricting projective chart coordinates to a diagonal hypersurface -/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Remarks.Fermat

attribute [local instance] MvPolynomial.gradedAlgebra

open Plane Plane.Adjunction HomogeneousLocalization

variable {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ)

local notation "ι" => signedSurfaceι n a
local notation "U" => chartOpen n a
local notation "A" => projectiveGrading K
local notation "B" => signedSurfaceGrading n a

/-- The inverse image of an ambient standard chart is the corresponding surface chart. -/
public theorem chart_preimage (i : Fin 4) :
    ι ⁻¹ᵁ (Threshold.referenceChart K 4 i).val = U i :=
  Proj.map_preimage_basicOpen (signedSurfaceQuotient n a) (signedSurface_irrelevant_le_map n a) _

/-- Pullback along the signed hypersurface inclusion preserves the standard ratios `Xⱼ/Xᵢ`. -/
public theorem pull_chartCoordinate (i j : Fin 4) :
    (ι).appLE (Threshold.referenceChart K 4 i).val (U i) (chart_preimage n a i).ge
        (Threshold.chartLinearSection K 4 i ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X K j⟩) =
      chartCoordinate n a i j := by
  let q := signedSurfaceQuotient n a
  let x := MvPolynomial.X (R := K) i
  let h : x ∈ A 1 := MvPolynomial.isHomogeneous_X K i
  let f := Threshold.chartLinearFraction K 4 i ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X K j⟩
  have he := ConcreteCategory.congr_hom
    (Proj.awayToSection_comp_appLE q (signedSurface_irrelevant_le_map n a) h) f
  change (ι).appLE _ _ (chart_preimage n a i).ge (Proj.awayToSection A x f) =
    Proj.awayToSection B (coordClass n a i) (Away.map q x f) at he
  rw [show Away.map q x f = chartRatio n a i j from ?_] at he
  · exact he
  have hf : f = Away.mk A h 1 (MvPolynomial.X j)
      (by simpa using MvPolynomial.isHomogeneous_X K j) := by
    apply val_injective
    simp only [f, Threshold.chartLinearFraction, val_mk, Away.val_mk, pow_one, x]
  rw [hf, Away.map_mk, chartRatio_eq_mk]

end AbcDConjecture.Remarks.Fermat
