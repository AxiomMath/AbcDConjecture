/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Arc tests for log canonical tensors

Function-field, valuation, and tensor hypotheses for a slope bound on the log canonical line.
-/

@[expose] public section
noncomputable section

open Module

namespace AbcDConjecture.Vojta.Geometry.Arc

/-- Function-field data for the arc criterion. The `x` are homogeneous coordinates with the
subfamily `B` cutting out the boundary. The valuations indexed by `α` have local pivots and
frames for measuring sections. The good valuations are those at which the resulting section is
required to be regular. -/
structure Data (k F ι α : Type) [Field k] [Field F] [Algebra k F] where
  x : ι → F
  one : ι
  x_one : x one = 1
  gen : IntermediateField.adjoin k (Set.range x) = ⊤
  B : Set ι
  good : α → Prop
  O : α → ValuationSubring F
  base_mem (v) (a : k) : algebraMap k F a ∈ O v
  cover (R : ValuationSubring F) (hR : ∀ a : k, algebraMap k F a ∈ R) :
    ∃ v, O v = R
  p : α → ι
  xp_ne (v) : x (p v) ≠ 0
  xp_pivot (v i) : x i / x (p v) ∈ O v
  q : α → ι
  q_mem (v) : q v ∈ B
  xq_ne (v) : x (q v) ≠ 0
  xq_pivot (v i) (hi : i ∈ B) : x i / x (q v) ∈ O v
  r : ℕ
  e : α → Basis (Fin r) F (Derivation k F F)
  y : α → Fin r → F
  y_ne (v i) : y v i ≠ 0
  y_mem (v i) : y v i ∈ O v
  y_inv_mem (v i) (h : x (p v) / x (q v) ∈ O v) : (y v i)⁻¹ ∈ O v
  dlog_y (v i j) : e v i (y v j) / y v j = if i = j then 1 else 0
  good_mem (v) (hv : good v) (i) (z : F) (hz : z ∈ O v) : e v i z ∈ O v
  good_boundary (v) (hv : good v) (i) :
    e v i (x (q v) / x (p v)) / (x (q v) / x (p v)) ∈ O v
  h : α → F
  h_ne (v) : h v ≠ 0
  big {s : Set F} (hs : s.Finite) : ∃ (n : ℕ) (c : F), 0 < n ∧ c ≠ 0 ∧
    ∀ v, h v ^ n * c ∈ O v ∧ ∀ z ∈ s, h v ^ n * c * z ∈ O v
  d : ℕ
  t : MultilinearMap F (fun _ : Fin d => Derivation k F F) F
  t_ne : t ≠ 0
  N : ℕ
  t_cost (v) (i : Fin d → Fin r) :
    (h v ^ N)⁻¹ * t (fun j => e v (i j)) ∈ O v

/-- The line `a * K_log - H` is rationally effective (some positive power has a nonzero section)
whenever `N * a > d`. -/
def Claim : Prop :=
  ∀ {k F ι α : Type} [Field k] [Field F] [Algebra k F] [CharZero k] [Finite ι]
    (S : Data k F ι α) (a : ℕ) (_ : S.d < S.N * a)
    (b : Basis (Fin S.r) F (Derivation k F F)),
    ∃ (m : ℕ) (c : F), 0 < m ∧ c ≠ 0 ∧
      ∀ v, S.good v → (b.det (S.e v) ^ a / S.h v) ^ m * c ∈ S.O v

end AbcDConjecture.Vojta.Geometry.Arc
