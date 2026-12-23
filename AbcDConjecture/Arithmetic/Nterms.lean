/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Finset.Lattice.Fold
import AbcDConjecture.Arithmetic.HeightSpecialization
import AbcDConjecture.Vojta.Unbounded.SharpHigherAbc

/-! # A height bound away from a homogeneous exceptional equation -/

public section

open scoped BigOperators
open MvPolynomial UniqueFactorizationMonoid

namespace AbcDConjecture

/-- The exponent `1 + ε` suffices off a hypersurface; for triples there is no exception
(Theorem 3). -/
theorem radical_bound_off_exceptionalHypersurface
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ (P : MvPolynomial (Fin n) ℚ) (C : ℝ), P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧ ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
        eval (fun i ↦ (x i.succ : ℚ)) P ≠ 0 →
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
          C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (1 + ε) := by
  exact nterms_of_sharpHigherAbc Vojta.Unbounded.sharp_higher_abc n hn ε hε

end AbcDConjecture
