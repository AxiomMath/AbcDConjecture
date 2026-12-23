/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Order.Defs.PartialOrder

/-! # The primitive representative of an integral vector -/

namespace AbcDConjecture.Arithmetic

/-- A nonzero integer vector is a positive integral multiple of a primitive vector. -/
public theorem exists_primitive_scaling
    {ι : Type*} [Fintype ι] (y : ι → ℤ) (hy : y ≠ 0) :
    ∃ (g : ℤ) (x : ι → ℤ), 0 < g ∧ (∀ i, y i = g * x i) ∧ Finset.univ.gcd x = 1 := by
  let g := Finset.univ.gcd y
  have hg_ne : g ≠ 0 := by
    intro hg
    exact hy (funext fun i => Finset.gcd_eq_zero_iff.mp hg i (Finset.mem_univ i))
  have hg_nonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
  have hdvd (i : ι) : g ∣ y i := Finset.gcd_dvd (Finset.mem_univ i)
  let x (i : ι) := (hdvd i).choose
  have hx (i : ι) : y i = g * x i := (hdvd i).choose_spec
  refine ⟨g, x, lt_of_le_of_ne hg_nonneg hg_ne.symm, hx, (mul_eq_left₀ hg_ne).mp ?_⟩
  calc
    g * Finset.univ.gcd x = Finset.univ.gcd (fun i => g * x i) := by
      rw [Finset.gcd_mul_left, Int.normalize_of_nonneg hg_nonneg]
    _ = g := Finset.gcd_congr rfl fun i _ => (hx i).symm

end AbcDConjecture.Arithmetic
