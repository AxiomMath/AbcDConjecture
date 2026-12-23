/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Geometry.Jacobian.IntegerCriterion
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.ClosedPointEstimate
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.IntegerReduction
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Counting.Model
import AbcDConjecture.Vojta.Geometry.Counting.Truncation
import AbcDConjecture.Vojta.Geometry.Height.HeightAndCounting
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings

/-!
# From integer Jacobians to the closed-point height inequality

Resolve the boundary and give the resolution a counting model and a Weil height for its
log canonical line. Moving contact bounds the local chart penalty on the resolution;
the uniform comparison of counting functions then descends the estimate.
-/

open AlgebraicGeometry CategoryTheory Filter
open AbcDConjecture.AlgebraicGeometry (IsProjective)

namespace AbcDConjecture.Vojta.Geometry

open ArithmeticJacobian ArithmeticJacobian.Bridge

/-- The bound for integer Jacobians implies the truncated inequality for closed points. -/
public theorem closedPointBound_of_integerJacobian (jac : Jacobian.IntegerJacobianBound) :
    ClosedPointTruncatedBound := by
  classical
  intro k _ _ X π _ _ _ D nc M A hA hK h wK wA r _ ε hε
  obtain ⟨Y, f, hf⟩ := exists_resolves π nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have := hf.integral
  have := hf.projective
  have := IsProjective.isProper (f ≫ π)
  obtain ⟨N, -⟩ := Model.exists_reductionModel (f ≫ π) ∅
  obtain ⟨g, wg⟩ := exists_isWeil (f ≫ π) (logCanonical (f ≫ π) (f ⁻¹' D))
  apply closedPointBound_of_resolution (boundedDegree_of_integerJacobian jac) nc M hf.birat hf.snc
    N _ hA wA wK wg (M.pull N f nc.isClosed) r hε
  intro ι u F _ _ x v c hc hv hd
  filter_upwards [N.center hf.snc.isClosed hc hv] with i hi
  cases he : v i with
  | inf _ => exact le_rfl
  | fin w =>
    let := (Spec.preimage ((x i).hom ≫ (f ≫ π))).hom.toAlgebra
    change step (.fin w) ≤ if _ then Real.log w.step else 0
    rw [ite_eq_left ((hi w he).mpr hd)]
    exact (step_eq_log w).le

end AbcDConjecture.Vojta.Geometry
