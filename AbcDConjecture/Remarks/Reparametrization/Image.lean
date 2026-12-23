/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! # The image of a rational reparametrization -/

namespace AbcDConjecture

/-- Substituting a nonconstant rational function for the parameter preserves the ideal of a
parametrized curve in the chart with denominator `b`. -/
public theorem vanishingIdeal_ratios_aeval_eq {K ι : Type*} [Field K]
    (a : ι → Polynomial K) (b : Polynomial K) (φ : RatFunc K) (hφ : ¬ ∃ c, φ = RatFunc.C c) :
    MvPolynomial.vanishingIdeal K
        {fun i ↦ Polynomial.aeval φ (a i) / Polynomial.aeval φ b} =
      MvPolynomial.vanishingIdeal K
        {fun i ↦ algebraMap (Polynomial K) (RatFunc K) (a i) /
          algebraMap (Polynomial K) (RatFunc K) b} := by
  have hinj := transcendental_iff_injective.mp (φ.transcendental_of_ne_C hφ)
  let σ : RatFunc K →ₐ[K] RatFunc K := IsFractionRing.liftAlgHom hinj
  let f := algebraMap (Polynomial K) (RatFunc K)
  have hσ (p : Polynomial K) : σ (f p) = Polynomial.aeval φ p :=
    IsFractionRing.lift_algebraMap hinj p
  ext p
  simp only [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  have h := MvPolynomial.comp_aeval_apply (f := fun i ↦ f (a i) / f b) σ p
  simp only [map_div₀, hσ] at h
  rw [← h]
  exact σ.map_eq_zero_iff

end AbcDConjecture
