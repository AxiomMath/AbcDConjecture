/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# A chart menu

Data for upgrading the Jacobian bound from generated expressions to
an arbitrary finite menu of rational charts. Each chart is a tuple of
nonzero rational functions whose logarithmic Jacobian is nonzero. We
keep these Jacobians up to a common rational factor, independent of
chart (it cancels by the product formula).
-/

@[expose] public section

noncomputable section
open AbcDConjecture.Transcendence.Arith AbcDConjecture.Vojta.Geometry KaehlerDifferential

namespace AbcDConjecture.Vojta.Unbounded.Switch.RationalCharts

/-- A finite collection of rational charts with Jacobians normalized by one common scale, and a
finite set of nonzero tests containing all entries and Jacobians. -/
structure Menu (s : Stage) (I A : Type) where
  x : I → s.K
  independent : AlgebraicIndependent ℚ x
  ℓ : Ω[s.K⁄ℚ] [⋀^I]→ₗ[s.K] s.K
  norm : ℓ (D ℚ s.K ∘ x) = 1
  f : A → I → s.K
  J : A → s.K
  scale : s.K
  jac (a) : ℓ (dlog ℚ ∘ f a) = scale * J a
  tests : Finset s.K
  mem_x (k) : x k ∈ tests
  mem_f (a k) : f a k ∈ tests
  mem_J (a) : J a ∈ tests
  mem_scale : scale ∈ tests
  nonzero {t} : t ∈ tests → t ≠ 0
  rational : ∀ t ∈ tests, t ∈ IntermediateField.adjoin ℚ (Set.range x)

namespace Menu
variable {s : Stage} {I A : Type} (m : Menu s I A)

/-- The logarithmic local contribution of a chart after its single-prime penalty. -/
def score (i) (v : Place (s.F i)) (a : A) : ℝ :=
  Real.log (v.abv (s.ev (m.J a) i)) -
    ArithmeticJacobian.penalty v (fun k => s.ev (m.f a k) i)

end Menu
end AbcDConjecture.Vojta.Unbounded.Switch.RationalCharts
