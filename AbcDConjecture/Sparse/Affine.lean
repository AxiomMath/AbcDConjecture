/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton
public import AbcDConjecture.Sparse.Partial
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Set.Finite.Basic
import AbcDConjecture.Sparse.WidthRational.Corollary
import AbcDConjecture.Sparse.WidthRational.Points

/-! # Theorem 5: affine rational zeros of a sparse polynomial -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- Theorem 5. The width condition bounds the rational zeros outside the proper subsum loci. -/
public theorem finite_affine_sparse_zeros {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hm : 3 ≤ f.support.card) (hdim : newtonDim f = n)
    (hw : cornerCount f * (f.support.card - 1).choose 2 < polyWidth f) :
    {r : Fin n → ℚ | eval₂ (Int.castRingHom ℚ) r f = 0 ∧ ∀ I, I.Nonempty → I ⊂ f.support →
      eval₂ (Int.castRingHom ℚ) r (partialForm f I) ≠ 0}.Finite := by
  simpa only [rationalPowerPoints, pow_one] using
    (finite_rationalPowerPoints f hm hdim).1 1 (by decide) (by simpa only [one_mul] using hw)

end AbcDConjecture.Sparse
