/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Finsupp.Weight

/-!
# Support conditions and real-weighted polynomials

These predicates bound the weights of monomials occurring in a polynomial.
The linear maps extract a coefficient in one variable block or project onto a given support.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC.Witt

open MvPolynomial

variable {σ τ R : Type*} [CommSemiring R]

/-- The predicate `P` holds on every monomial in the support. -/
def OnSupp (P : (σ →₀ ℕ) → Prop) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, P m

/-- Every monomial in the support has weight at most `d`. -/
def Deg (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f

/-- Every monomial in the support has weight at least `d`. -/
def Low (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f

/-- The polynomial vanishes through weight `d`. -/
def High (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f

/-- Every monomial in the support has weight exactly `d`. -/
def Homog (w : σ → ℝ) (d : ℝ) (f : MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f

/-- Coefficient extraction on the first block of variables. -/
def coeffL (m : σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap

open Classical in
/-- Projection onto monomials satisfying `P`. -/
def keep (P : (σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e : MvPolynomial σ R ≃ₗ[R] ((σ →₀ ℕ) →₀ R) := AddMonoidAlgebra.coeffLinearEquiv R
  let g : ((σ →₀ ℕ) →₀ R) →ₗ[R] ((σ →₀ ℕ) →₀ R) :=
    { Finsupp.filterAddHom P with
      map_smul' := fun _ _ => Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)

end AbcDConjecture.ABC.Witt
