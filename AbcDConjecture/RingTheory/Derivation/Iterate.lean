/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Function.Iterate

/-!
# The product rule for iterated derivations

`iteratedDerivation_mul` expresses the `n`th iterate of a derivation on a product as the binomial
sum of products of iterates whose orders add to `n`.
-/

namespace AbcDConjecture.RingTheory.Derivation

open Finset

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The higher Leibniz rule for powers of a derivation as a linear endomorphism. -/
public theorem iteratedDerivation_mul (δ : Derivation K R R) (n : ℕ) (x y : R) :
    (δ.toLinearMap ^ n) (x * y) = ∑ ij ∈ antidiagonal n,
      (n.choose ij.1 : R) * ((δ.toLinearMap ^ ij.1) x * (δ.toLinearMap ^ ij.2) y) := by
  induction n generalizing x y with
  | zero => simp [Module.End.pow_apply]
  | succ n ih =>
    rw [Module.End.iterate_succ, LinearMap.comp_apply, Derivation.coeFn_coe, δ.leibniz,
      smul_eq_mul, smul_eq_mul, mul_comm y, map_add, ih, ih,
      sum_antidiagonal_choose_succ_mul (fun i j => (δ.toLinearMap ^ i) x * (δ.toLinearMap ^ j) y) n]
    simp only [Module.End.iterate_succ, LinearMap.comp_apply, Derivation.coeFn_coe]
    congr 1
    refine sum_congr rfl fun ij hij => ?_
    rw [← mem_antidiagonal.mp hij, Nat.choose_symm_add]

end AbcDConjecture.RingTheory.Derivation
