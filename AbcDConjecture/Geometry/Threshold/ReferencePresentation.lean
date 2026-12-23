/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
public import AbcDConjecture.Geometry.Threshold.ReferenceCharts
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Proj.Tautological
public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import AbcDConjecture.Geometry.Coordinate
import AbcDConjecture.Geometry.Threshold.ProjBaseChange
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Chart
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.CartierLine
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Sigma.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span

/-! # The tautological presentation of the reference divisor line -/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AbcDConjecture.AlgebraicGeometry (PSpace)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap isUnit_rawMap)
open AbcDConjecture.Transcendence (LineBundle)

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

open ProjCoefficientChange

variable (R : Type) [CommRing R] (n : ℕ)

local notation "A" => homogeneousSubmodule (Fin n)
local notation "P" => Proj (A R)

/-- The canonical map from polynomial projective space to the absolute projective space. -/
@[expose] public def referenceAbsolute : P ⟶ PSpace (Fin n) :=
  Proj.map (gradedMap (Int.castRingHom R)) (irrelevant_le_map (Int.castRingHom R))

/-- The pullback of the absolute tautological line. -/
@[expose] public def referenceO1 : Line P := lineMap (referenceAbsolute R n) (PSpace.O1 (Fin n))

/-- The pullback of a standard coordinate section in the tautological presentation. -/
@[expose] public def referenceRawCoord (j : Fin n) : Raw P :=
  rawMap (referenceAbsolute R n) (PSpace.X j)

private theorem absolute_chart_ratio (i j : Fin n) :
    (⟨PSpace.chart i, PSpace.ratio i j⟩ : Σ U : (PSpace (Fin n)).Opens, Γ(PSpace (Fin n), U)) =
      ⟨Proj.basicOpen (A ℤ) (X i), Proj.awayToSection (A ℤ) (X i) (ratio ℤ i j)⟩ :=
  eq_of_heq (Sigma.mk.inj_iff.mp (PSpace.chart_ratio_eq_proj i j)).2

/-- The inverse image of a standard absolute chart is the corresponding polynomial chart. -/
public theorem referenceAbsolute_preimage_chart (i : Fin n) :
    referenceAbsolute R n ⁻¹ᵁ PSpace.chart i = (referenceChart R n i).1 := by
  have hc : PSpace.chart i = Proj.basicOpen (A ℤ) (X i) :=
    congrArg Sigma.fst (absolute_chart_ratio n i i)
  rw [hc, referenceChart_val]
  let φ := Int.castRingHom R
  change Proj.map (gradedMap φ) (irrelevant_le_map φ) ⁻¹ᵁ Proj.basicOpen (A ℤ) (X i) = _
  rw [Proj.map_preimage_basicOpen, gradedMap_apply, MvPolynomial.map_X]

/-- Pullback identifies the absolute ratio `Xⱼ/Xᵢ` with the chart fraction over `R`. -/
public theorem referenceAbsolute_appLE_ratio (i j : Fin n) :
    (referenceAbsolute R n).appLE (PSpace.chart i) (referenceChart R n i).1
        (referenceAbsolute_preimage_chart R n i).ge (PSpace.ratio i j) =
      chartLinearSection R n i ⟨X j, isHomogeneous_X R j⟩ := by
  let Q (p : Σ U : (PSpace (Fin n)).Opens, Γ(PSpace (Fin n), U)) :=
    ∀ h : (referenceChart R n i).1 ≤ referenceAbsolute R n ⁻¹ᵁ p.1,
      (referenceAbsolute R n).appLE p.1 (referenceChart R n i).1 h p.2 =
        chartLinearSection R n i ⟨X j, isHomogeneous_X R j⟩
  suffices Q ⟨PSpace.chart i, PSpace.ratio i j⟩ from this _
  rw [absolute_chart_ratio n i j]
  intro hle
  let φ := Int.castRingHom R
  let F := gradedMap (ι := Fin n) φ
  have h (s : MvPolynomial (Fin n) R) (e : F (X i) = s) :
      (referenceAbsolute R n).appLE (Proj.basicOpen (A ℤ) (X i)) (Proj.basicOpen (A R) s)
          (by
            change _ ≤ Proj.map F (irrelevant_le_map φ) ⁻¹ᵁ Proj.basicOpen (A ℤ) (X i)
            rw [Proj.map_preimage_basicOpen, e])
          (Proj.awayToSection (A ℤ) (X i) (ratio ℤ i j)) =
        Proj.awayToSection (A R) s (chartMapAt φ i e (ratio ℤ i j)) := by
    subst s
    exact ConcreteCategory.congr_hom
      (Proj.awayToSection_comp_appLE F (irrelevant_le_map φ) (isHomogeneous_X ℤ i)) (ratio ℤ i j)
  have hh := h (X i) (MvPolynomial.map_X φ i)
  change _ = Proj.awayToSection (A R) (X i) (chartMap φ i (ratio ℤ i j)) at hh
  rw [chartMap_ratio] at hh
  exact hh

/-- The pulled-back coordinate sections are regular in the tautological presentation. -/
public theorem referenceRawCoord_reg (j : Fin n) :
    (referenceO1 R n).Reg (referenceRawCoord R n j) :=
  (PSpace.generates_pull_X (referenceAbsolute R n)).reg j

/-- The pulled-back coordinate `Xᵢ` is a unit exactly on the `i`-th chart. -/
public theorem referenceRawCoord_isUnit (i : Fin n) (x : P) :
    IsUnit (referenceRawCoord R n i x) ↔ x ∈ (referenceChart R n i).1 := by
  rw [referenceRawCoord, isUnit_rawMap, PSpace.isUnit_X]
  change x ∈ referenceAbsolute R n ⁻¹ᵁ PSpace.chart i ↔ _
  rw [referenceAbsolute_preimage_chart]

/-- In the frame of the `i`-th coordinate, the `j`-th coordinate is the germ of `Xⱼ/Xᵢ`. -/
public theorem referenceRawCoord_mul_germ (i j : Fin n) (x : P)
    (hx : x ∈ (referenceChart R n i).1) :
    referenceRawCoord R n i x * (P).presheaf.germ _ x hx
        (chartLinearSection R n i ⟨X j, isHomogeneous_X R j⟩) = referenceRawCoord R n j x := by
  rw [← referenceAbsolute_appLE_ratio R n i j]
  exact (PSpace.hasCoords_pull_X (referenceAbsolute R n)).mul_appLE_ratio i j
    (referenceAbsolute_preimage_chart R n i).ge x hx

private def referenceRawEquation : Raw P := -(∑ j : Fin n, referenceRawCoord R n j)

private theorem referenceRawEquation_reg : (referenceO1 R n).Reg (referenceRawEquation R n) := by
  unfold referenceRawEquation
  apply LineBundle.Reg.neg
  have hsum (t : Finset (Fin n)) : (referenceO1 R n).Reg (∑ j ∈ t, referenceRawCoord R n j) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using LineBundle.reg_zero (referenceO1 R n)
    | insert j t hj ih =>
      rw [Finset.sum_insert hj]
      exact (referenceRawCoord_reg R n j).add ih
  exact hsum Finset.univ

private theorem referenceRawCoord_mul_equation (i : Fin n) (x : P)
    (hx : x ∈ (referenceChart R n i).1) :
    referenceRawCoord R n i x * (P).presheaf.germ _ x hx (referenceEquation R n i) =
      referenceRawEquation R n x := by
  let v (j : Fin n) : A R 1 := ⟨X j, isHomogeneous_X R j⟩
  have hf : referenceForm R n = -(∑ j, v j) := by
    apply Subtype.ext
    change zeroSumCoord R n 0 = (A R 1).subtype (-(∑ j, v j))
    rw [zeroSumCoord_zero, map_neg, map_sum]
    rfl
  rw [referenceEquation, hf, map_neg, map_sum, map_neg, map_sum, mul_neg, Finset.mul_sum]
  simp only [v, referenceRawCoord_mul_germ, referenceRawEquation, Pi.neg_apply, Finset.sum_apply]

open Vojta Vojta.Comparison Vojta.Geometry

private theorem reference_cuts (k : Type) [Field k] (hn : 2 ≤ n) :
    Cuts (referenceDivisor k n) (referenceO1 k n) (referenceRawEquation k n) := by
  refine ⟨referenceRawEquation_reg k n, fun x => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_referenceChart k n x
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _ (referenceChart k n i) x hi,
    referenceDivisor_ideal_chart (k := k) (n := n) hn i, Ideal.map_span, Set.image_singleton,
    ← referenceRawCoord_mul_equation k n i x hi]
  exact (Ideal.span_singleton_mul_left_unit ((referenceRawCoord_isUnit k n i x).mpr hi) _).symm

/-- Every divisor line of the reference hyperplane is presented by the pullback of absolute
`O(1)` along the coefficient map. -/
public theorem reference_represents (k : Type) [Field k] (hn : 2 ≤ n)
    {H : (Proj (A k)).Modules} (hH : LineOf (referenceDivisor k n) H) :
    Represents (referenceO1 k n) H := by
  have he := reference_effectiveCartier (k := k) (n := n) hn
  have hc := (effectiveCartier_iff _).mp he
  exact ((lineOf_iff he).mp hH).congr ((cuts_cartier hc).isomorphic (reference_cuts n k hn) hc)

end

end AbcDConjecture.Threshold
