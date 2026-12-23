/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.FunctionField
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalFormula
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The logarithmic Jacobian atlas of an SNC pair

A finite arithmetic log atlas has dlog determinants giving local log canonical frames. Its
coordinates lie in the function field, with regular unit representatives off the boundary.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Spec (.of k)} [IsProper π] {D : Set X}

/-- The log canonical line of a proper integral SNC pair over a number field admits a
finite arithmetic atlas, with unit coordinates off the boundary. -/
theorem atlas_of_snc (snc : SNC π D) :
    letI : CharZero X.functionField := charZero_of_injective_ringHom (spFn π).injective
    Nonempty (Atlas (logCanonical π D) D) := by
  let : CharZero X.functionField := charZero_of_injective_ringHom (spFn π).injective
  let := (spFn π).toAlgebra
  have : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
  obtain ⟨n, b, s, hn, hs, hdet⟩ := chartGeneratorThm snc
  apply atlas_of_relative n b s hs
  intro x
  obtain ⟨z, hz⟩ := snc.exists_logChart x (hn x)
  obtain ⟨u, hu, he⟩ := hdet x z hz
  let f := algebraMap (X.presheaf.stalk x) X.functionField ∘ z
  exact ⟨f, u, hz.toFn_ne_zero, hu, he,
    fun hx i => exists_raw_unit (hz.isUnit_off snc.isClosed hx i)⟩

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge
