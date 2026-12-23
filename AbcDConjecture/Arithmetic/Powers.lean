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
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Finite.Basic
import AbcDConjecture.Arithmetic.Abcd
import AbcDConjecture.Arithmetic.SignedPowers
import AbcDConjecture.Geometry.FixedExponent
import Mathlib.Tactic.NormNum.Basic

/-! # Finiteness for four signed powers with varying exponent -/

public section

namespace AbcDConjecture

/-- Primitive non-diagonal solutions of `x^k + y^k ± z^k = w^k`, including the exponent
(Theorem 8.1). -/
theorem finite_fourTerm_signedPowers :
    {p : (Fin 4 → ℤ) × ℕ | 9 ≤ p.2 ∧ (∀ i, p.1 i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : ℤˣ,
        p.1 0 ^ p.2 + p.1 1 ^ p.2 + (e : ℤ) * p.1 2 ^ p.2 = p.1 3 ^ p.2 ∧
        NoVanishingSubsum Finset.univ ![p.1 0 ^ p.2, p.1 1 ^ p.2, (e : ℤ) * p.1 2 ^ p.2,
          -(p.1 3 ^ p.2)]}.Finite := by
  obtain ⟨C, hbound⟩ := fourTerm_radical_exponent_sharp.1 (1 / 4) (by norm_num)
  exact Arithmetic.finite_fourTerm_signedPowers_of_bounds hbound
    (fun k hk _ e ↦ finite_nondiagonal_signedFermatPoints k hk e)

end AbcDConjecture
