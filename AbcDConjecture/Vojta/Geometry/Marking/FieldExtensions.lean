/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Lang.FinitenessCriterion
public import AbcDConjecture.Vojta.Geometry.Lang.Induction
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Lang.DenseGeometricIntegral
import AbcDConjecture.Vojta.Geometry.Lang.IntegralFiniteness
import Mathlib.Algebra.Algebra.Tower
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.EssentialFiniteness

/-!
# Finiteness over extensions of finitely generated fields

Specialization induction controls admissible sets over a finitely generated field. To
control the integral sections prescribed over an arbitrary finitely generated extension,
apply the induction over the extension, and use the geometric exceptional locus of the
original pair to bound the exceptional locus upstairs.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.Lang

/-- The marked-curve induction and the number-field base case control both rational
points and integral sections over every allowed finitely generated extension. -/
public theorem strongBombieriLang_of_specialization (nf : NumberFieldFiniteness)
    (cs : CurveSpecialization)
    (geo : ∀ {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
      {X : Scheme.{0}} (π : X ⟶ Spec (.of K)) [GeometricallyIntegral π], Projective π →
        ∀ {D : Set X}, IsClosed D → D ≠ Set.univ → Pair π D → PairFacts π D) :
    StrongBombieriLang := by
  intro K _ _ hK X π _ hp D hD hD' hpair L _ _ hL
  have : Algebra.EssFiniteType ℚ K := IntermediateField.fg_top_iff.mp hK
  have : Algebra.EssFiniteType K L := IntermediateField.fg_top_iff.mp hL
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have := Algebra.EssFiniteType.comp ℚ K L
  let a := Spec.algebraMap K L
  let q := pullback.snd π a
  let j := pullback.fst π a
  have sq : IsPullback j q π a := .of_hasPullback ..
  have hq : Projective q := (Comparison.projective_iff q).mpr
    (AbcDConjecture.AlgebraicGeometry.IsProjective.of_isPullback sq
      ((Comparison.projective_iff π).mp hp))
  have props := geo π hp hD hD' hpair
  apply finite_points_and_sections π hD
  intro _ P hP good
  apply finiteness_of_numberFields_of_curveSpecialization nf cs q hq (hD.preimage j.continuous) hP
  rintro x hx z ⟨y, hy, h⟩
  apply good x hx (Set.mem_range_self z)
  let b := Spec.algebraMap L (AlgebraicClosure L)
  let s := pullback.fst q b
  have pb := (IsPullback.of_hasPullback q b).paste_horiz sq
  have mem : y ∈ (s ≫ j) ⁻¹' exceptionalLocus π D := by
    rw [props.geometric pb]
    exact hy
  change j (x z) ∈ exceptionalLocus π D
  rw [← h]
  exact mem

end AbcDConjecture.Vojta.Geometry.Lang
