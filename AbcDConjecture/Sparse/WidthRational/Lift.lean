/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finsupp.Basic

/-! # The exponent map for power-homogenization -/

@[expose] public noncomputable section

namespace AbcDConjecture.Sparse

/-- Adjoin the homogenizing coordinate and multiply all exponents by `d`. -/
def liftExponent {n : ℕ} (D d : ℕ) (e : Fin n →₀ ℕ) :
    Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (d * (D - ∑ i, e i)) (fun i ↦ d * e i))

/-- Homogenization followed by substituting the `d`th power in every variable. -/
def powerHomogenize {n : ℕ} {R : Type*} [CommSemiring R]
    (d : ℕ) (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain (liftExponent f.totalDegree d)
    (AddMonoidAlgebra.coeff f))

end AbcDConjecture.Sparse
