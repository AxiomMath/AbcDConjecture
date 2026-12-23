/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Wronskian
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Choose

/-! # Wronskian transport by constant column operations for Proposition 6.1 -/

public section

namespace AbcDConjecture.Extended.Granville

open Vojta.Unbounded.Four.LowGenus

/-- Expressing one family in the span of another changes the Wronskian by a scalar, as in the basis
change for Proposition 6.1. -/
theorem wr_of_mem_span {k R : Type*} [Field k] [CommRing R]
    [Algebra k R] (D : Derivation k R R) {n : ℕ} (f y : Fin n → R)
    (hf : ∀ j, f j ∈ Submodule.span k (Set.range y)) : ∃ c : k, wr D f = c • wr D y := by
  classical
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun k).mp (hf j)
  let A : Matrix (Fin n) (Fin n) k := Matrix.of fun l j => a j l
  let W (v : Fin n → R) := Matrix.of fun i j : Fin n => (D.toLinearMap ^ i.val) (v j)
  have hmul : W f = W y * (algebraMap k R).mapMatrix A := by
    ext i j
    rw [Matrix.mul_apply]
    change (D.toLinearMap ^ i.val) (f j) =
      ∑ l : Fin n, (D.toLinearMap ^ i.val) (y l) * algebraMap k R (a j l)
    rw [← ha j, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [LinearMap.map_smul, Algebra.smul_def, mul_comm]
  refine ⟨A.det, ?_⟩
  change (W f).det = A.det • (W y).det
  rw [hmul, Matrix.det_mul, ← RingHom.map_det, Algebra.smul_def, mul_comm]

end AbcDConjecture.Extended.Granville
