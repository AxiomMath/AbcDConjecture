/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.MonoidAlgebra.Defs

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.PolyAction

/-- Index of monomials in `σ` of degree at most `d`. -/
@[ext]
structure Mon (σ : Type*) (d : ℕ) where
  val : σ →₀ ℕ
  le : val.degree ≤ d

variable {σ τ : Type*} {d : ℕ}

namespace Mon

instance : Zero (Mon σ d) := ⟨⟨0, by simp⟩⟩

@[simp] lemma val_zero : (0 : Mon σ d).val = 0 := rfl

theorem val_injective : Function.Injective (@val σ d) := fun _ _ => Mon.ext

def equivSubtype : Mon σ d ≃ {v : σ →₀ ℕ | v.degree ≤ d} where
  toFun m := ⟨m.val, m.le⟩
  invFun v := ⟨v.val, v.property⟩

instance [Finite σ] : Fintype (Mon σ d) :=
  letI := (Finsupp.finite_of_degree_le (σ := σ) d).fintype
  Fintype.ofEquiv _ equivSubtype.symm

instance [DecidableEq σ] : DecidableEq (Mon σ d) :=
  val_injective.decidableEq

instance : Inhabited (Mon σ d) := ⟨0⟩

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

/-- Column of monomial evaluations up to degree `d`. -/
def evalVec {R : Type*} [CommMonoid R] (d : ℕ) (x : σ → R) : Mon σ d → R :=
  fun m => m.val.prod (fun i n => x i ^ n)

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Coefficient matrix of a polynomial substitution on two lists of monomials. -/
def subMat {I J : Type*} (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    (f : τ → MvPolynomial σ R) : Matrix I J R :=
  .of fun i j => ((out i).prod fun k n => f k ^ n).coeff (inp j)

variable [Fintype σ]

/-- Affine map as a row family of polynomials. -/
def affine (M : Matrix τ σ R) (b : τ → R) (i : τ) : MvPolynomial σ R :=
  (∑ j, C (M i j) * X j) + C (b i)

/-- Affine map acting covariantly on evaluation columns. -/
def affMat (d : ℕ) (M : Matrix τ σ R) (b : τ → R) : Matrix (Mon τ d) (Mon σ d) R :=
  subMat Mon.val Mon.val (affine M b)

end AbcDConjecture.Transcendence.PolyAction
