/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Local generators for the log canonical line

A local logarithmic chart is an étale coordinate system whose product generates the stalk
of the ideal of the reduced boundary. The determinant of the logarithmic derivatives of its
coordinates describes a generator of the log canonical line, up to one generic scalar.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw atGen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (Chart rdim)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (stalk)
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

namespace AbcDConjecture.Vojta.Geometry

/-- Étale coordinates whose product cuts out the reduced boundary at the specified point. -/
structure IsLogChart {X S : Scheme.{0}} (f : X ⟶ S) (D : Set X) (x : X) {ι : Type} [Fintype ι]
    (z : ι → X.presheaf.stalk x) : Prop where
  chart : Chart f x z
  eqn : stalk (vanishingIdeal (Closeds.closure D)) x = Ideal.span {∏ i, z i}

open KaehlerDifferential

/-- The dlog determinant description of a local generator, with a common choice of generic
basis and scalar that works for all charts. -/
def ChartGeneratorThm : Prop :=
  ∀ {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Spec (.of k)} {D : Set X},
    SNC π D → letI := (spFn π).toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) X.functionField Ω[X.functionField⁄k]) (c : X.functionField),
      (∀ x : X, rdim π x = n) ∧ c ≠ 0 ∧
      ∀ (x : X) (z : Fin n → X.presheaf.stalk x), IsLogChart π D x z →
        ∃ u : (Raw X)ˣ, (logCanonical π D).RegAt x u.val ∧
          atGen X u.val = c * b.det (fun i =>
            let a := algebraMap (X.presheaf.stalk x) X.functionField (z i)
            a⁻¹ • KaehlerDifferential.D k X.functionField a)

end AbcDConjecture.Vojta.Geometry
