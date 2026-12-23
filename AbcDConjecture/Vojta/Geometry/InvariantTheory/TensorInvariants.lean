/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Equivariant tensor contractions along optimal flags

A nonzero multilinear form over a field of characteristic zero admits full flags on its factor
spaces such that a contraction of tensor copies is nonzero and equivariant under flag-preserving
changes of basis. The associated bounds hold over valuation rings and for nonarchimedean absolute
values.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Geometry.InvariantTheory

open Module

variable {K : Type} [Field K]

/-- When `e` is a basis and `b` is a tuple, `Upper e b` says the change of
basis matrix is upper triangular: `b j` belongs to the span of `e k` with `k ≤ j`. -/
def Upper {n : ℕ} {E : Type} [AddCommGroup E] [Module K E] (e : Basis (Fin n) K E)
    (b : Fin n → E) : Prop :=
  ∀ j k, j < k → e.repr (b j) k = 0

/-- Adapted bases, increasing weights, and a nonzero contraction scalar with bounds over
valuation rings and under nonarchimedean absolute values. -/
structure Certificate {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (n : ι → ℕ) (t : MultilinearMap K E K) where
  basis (i : ι) : Basis (Fin (n i)) K (E i)
  w (i : ι) : Fin (n i) → ℕ
  m : ℕ
  m_pos : 0 < m
  w_mono (i : ι) : Monotone (w i)
  w_sum (i : ι) : ∑ j, w i j = m
  q : K
  q_ne : q ≠ 0
  mem (O : ValuationSubring K)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (c : K)
    (_ : ∀ j : ∀ i, Fin (n i), c * t (fun i => b i (j i)) ∈ O) :
    c^m * q * ∏ i, ∏ j, ((basis i).repr (b i j) j)^w i j ∈ O
  le (v : AbsoluteValue K ℝ) (_ : IsNonarchimedean v)
    (b : ∀ i, Basis (Fin (n i)) K (E i))
    (_ : ∀ i, Upper (basis i) (b i))
    (d : ∀ i, Fin (n i) → ℝ)
    (c : ℝ)
    (_ : ∀ j : ∀ i, Fin (n i), v (t (fun i => b i (j i))) ≤ c * ∏ i, d i (j i)) :
    v q * ∏ i, ∏ j, v ((basis i).repr (b i j) j)^w i j ≤
      c^m * ∏ i, ∏ j, (d i j)^w i j

/-- Existence of certificates and triangularization over valuation rings. -/
structure TensorPrinciple : Prop where
  exists_cert {K ι : Type} [Field K] [CharZero K] [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    (n : ι → ℕ) (hdim : ∀ i, finrank K (E i) = n i)
    {t : MultilinearMap K E K} (ht : t ≠ 0) :
    Nonempty (Certificate n t)
  triangulate {K : Type} [Field K]
    {n : ℕ} {E : Type} [AddCommGroup E] [Module K E]
    (O : ValuationSubring K) (e b : Basis (Fin n) K E) :
    ∃ c : Basis (Fin n) K E, Upper e c ∧
      (∀ j k, c.repr (b j) k ∈ O) ∧ (∀ j k, b.repr (c j) k ∈ O)

end AbcDConjecture.Vojta.Geometry.InvariantTheory
