/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Truncated counting on a proper model over the ring of S-integers -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField
open AbcDConjecture.Vojta

namespace AbcDConjecture.Normalization

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
variable {F : Type} [Field F] [NumberField F] [Algebra k F]

/-- Count each prime of contact once, excluding the finite primes of the model's set of places. -/
def relativeCount (M : CountingModel π) (D : Set X) (y : Pt π F) : ℝ := by
  classical
  exact (∑ᶠ w, if Hit M D y w then logAbsoluteNorm w else 0) / Module.finrank k F

/-- The relative and absolute counts use the same reductions and differ only in degree. -/
theorem relativeCount_eq (M : CountingModel π) (D : Set X) (y : Pt π F) :
    relativeCount M D y = (Module.finrank ℚ k : ℝ) * count M D y := by
  have hk : (Module.finrank ℚ k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := k)).ne'
  rw [relativeCount, count, ← Module.finrank_mul_finrank ℚ k F, Nat.cast_mul,
    div_mul_eq_div_div_swap, ← mul_div_assoc, mul_div_cancel_left₀ _ hk]

end AbcDConjecture.Normalization
