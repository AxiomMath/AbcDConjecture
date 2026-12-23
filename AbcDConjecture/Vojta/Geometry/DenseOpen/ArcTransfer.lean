/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.LineBundle.RationalSections
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Etale.Basic

/-!
# Arc criterion for rational effectivity on schemes

On a smooth projective integral variety, a sufficiently negatively twisted log-cotangent
tensor implies rational effectivity for a twist of a log canonical power. The log canonical
bundle and the boundary are supplied with compatible local coordinates, as on an SNC pair.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw fnLocal atGen)
open AbcDConjecture.Transcendence.LineBundle (coeff Reg RegAt)

namespace AbcDConjecture.Vojta.Geometry.DenseOpen

/-- From a twisted log-cotangent tensor to a twisted log canonical power. -/
def ArcGoal : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Spec (.of k)) [IsProjective π] [Smooth π] (K B H : Line Y) (σ : Raw Y)
    (_ : B.Reg σ) (_ : Big H),
    letI := (spFn π).toAlgebra
    ∀ (n : ℕ) (b : Module.Basis (Fin n) Y.functionField Ω[Y.functionField⁄k])
      (c : Y.functionField) (_ : c ≠ 0)
      {Slots : Type} [Fintype Slots] (P : MvPolynomial (Slots × Fin n) Y.functionField) (N a : ℕ)
      (_ : P ≠ 0) (_ : P.totalDegree < a * N)
      (_ : ∀ y : Y,
        ∃ (z : Fin n → Y.presheaf.stalk y)
          (e : Module.Basis (Fin n) Y.functionField Ω[Y.functionField⁄k]),
          (letI := (spOs π y).toAlgebra
           letI := (aeval (R := k) z).toRingHom.toAlgebra
           Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Y.presheaf.stalk y)) ∧
          (∀ i, z i ≠ 0) ∧
          Associated (σ y) (∏ i, z i) ∧
          (∀ i, e i = dlog k (algebraMap (Y.presheaf.stalk y) Y.functionField (z i))) ∧
          (∃ s, K.RegAt y s ∧ IsUnit (s y) ∧ atGen Y s = c * b.det e) ∧
          ∀ m, (aeval (fun ij : Slots × Fin n =>
                ∑ l, C (e.repr (b ij.2) l) * X (ij.1, l)) P).coeff m /
            (H.coeff y) ^ N ∈ fnLocal Y y),
      QEff (K ^ a / H)

end AbcDConjecture.Vojta.Geometry.DenseOpen
