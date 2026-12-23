/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

/-!
# Riemann-space growth implies bigness

On a curve, a divisor of positive canonical degree and a weak Riemann–Roch lower bound give linear
growth of the dimensions of global sections.
-/

public section

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

variable {k : Type} {F : Type*} [Field k] [Field F] [Algebra k F]

/-- A divisor of degree at least two gives at least `n` sections for `n ≥ g`, provided the
Riemann space of `nD` injects into the sections of the corresponding tensor power. -/
theorem big_of_riemannSpaces {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) (L : X.Modules)
    (hdim : topologicalKrullDim X = 1) (D : Divisor k F) (hD : 2 ≤ deg D)
    (hRR : ∀ n : ℕ, deg (n • D) + 1 - (genus k F : ℤ) ≤ (ell (n • D) : ℤ))
    (hsections : ∀ n : ℕ, 0 < n → ell (n • D) ≤
      Vojta.dimensionOfSections π (Vojta.tensorPow L n)) : Vojta.Big π L := by
  refine ⟨1, by simpa, 1, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (genus k F))] with n hn
  have hn' : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left ..).trans hn)
  have hng : (genus k F : ℤ) ≤ n := by exact_mod_cast (le_max_right 1 _).trans hn
  have h := hRR n
  rw [map_nsmul, nsmul_eq_mul] at h
  have hm := mul_le_mul_of_nonneg_left hD (Int.natCast_nonneg n)
  have he : n ≤ ell (n • D) := by
    exact_mod_cast (show (n : ℤ) ≤ (ell (n • D) : ℤ) by linarith only [h, hm, hng])
  simpa using he.trans (hsections n hn')

end AbcDConjecture.Plane
