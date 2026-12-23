/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.OpenHeight.ClosedPoints
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.GeometricFacts
import AbcDConjecture.Vojta.Geometry.Lang.HeightFiniteness
import AbcDConjecture.Vojta.Geometry.Lang.SpecializeStep
import AbcDConjecture.Vojta.Geometry.Marking.FieldExtensions
import AbcDConjecture.Vojta.Geometry.Marking.VerticalDivisors
import AbcDConjecture.Vojta.Geometry.Numerical.GeometricThreshold

/-!
# Integral finiteness from the open height bound

Northcott supplies the number-field base case. The marked total space and separation of
its sections at a high-degree point give the induction step on transcendence degree.
Over the resulting finitely generated extension the bound for admissible sets applies to
all the sections of each separated arithmetic model, not only the projective points.
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry

/-- The closed-point height inequality on the geometric open implies strong Bombieri–Lang,
over every finitely generated extension and for every separated arithmetic model in the
integral-section assertion. -/
public theorem integralFiniteness_of_heightBound (B : ClosedPointOpenHeightBound) :
    StrongBombieriLang := by
  have nf : Lang.NumberFieldFiniteness := numberFieldFiniteness_of_heightBound B (by
    intro K _ _ X p _ hp hd D hD hne hpair H hH ha
    exact (Numerical.tau_valid hp hD hne hpair hH ha hd).pos)
  have cs : Lang.CurveSpecialization :=
    Lang.curve_specialization_of_marking (by
      intro K _ _ _ X p _ hp D hD hne hpair
      exact Comparison.pairFacts hp hD hne hpair) Mark.marking
  apply Lang.strongBombieriLang_of_specialization nf cs
  intro K _ _ _ X p _ hp D hD hne hpair
  exact Comparison.pairFacts hp hD hne hpair

end AbcDConjecture.Vojta.Geometry
