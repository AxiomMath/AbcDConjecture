/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Filter.Cofinite
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Order.Filter.Basic

/-!
# Local frames for a divisor

A section times a local equation of the divisor is regular at the place by the defining order
bounds. Its residue is the value of the section in that frame; no Riemann–Roch hypothesis is
needed.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- Local equations for a divisor, used to express section evaluations in local frames. -/
structure Frame (D : Divisor k F) where
  /-- A function giving the local equation at each place. -/
  u : Place k F → F
  /-- The local equation is nonzero. -/
  ne (P) : u P ≠ 0
  /-- Its order is the coefficient of the divisor at that place. -/
  ord (P) : P.ord (u P) = D P

namespace Frame

variable {D : Divisor k F} (T : Frame D) {f : F}

/-- Normalization of the places supplies a local frame for every divisor. -/
theorem exists_frame (D : Divisor k F) : Nonempty (Frame D) :=
  ⟨⟨fun P => (P.exists_ord_eq (D P)).choose,
    fun P => (P.exists_ord_eq _).choose_spec.1,
    fun P => (P.exists_ord_eq _).choose_spec.2⟩⟩

/-- Multiplying a nonzero function by the local equation adds the divisor coefficient to
its order. -/
theorem ord_mul (P : Place k F) (hf : f ≠ 0) :
    P.ord (T.u P * f) = D P + P.ord f := by
  rw [P.ord_mul (T.ne P) hf, T.ord]

/-- A section of the Riemann space becomes regular after multiplication by the local equation. -/
theorem reg (P : Place k F) (hf : f ∈ space D) : P.Reg (T.u P * f) := by
  by_cases h0 : f = 0
  · simp [h0]
  change f = 0 ∨ ∀ Q, -D Q ≤ Q.ord f at hf
  rw [Place.Reg, T.ord_mul P h0]
  simpa only [add_comm] using neg_le_iff_add_nonneg.mp (hf.resolve_left h0 P)

/-- Value at a place in the local frame, intended for functions in the Riemann space. -/
def eval (P : Place k F) (f : F) : k := P.res (T.u P * f)

/-- The zero section has value zero in any frame. -/
theorem eval_zero (P : Place k F) : T.eval P 0 = 0 := by simp [eval]

section Residues

variable [PlaceTheory.{u, v} k] [IsCurve k F]

/-- The value of a nonzero function in the frame is nonzero exactly when its order
cancels the local divisor coefficient. -/
theorem eval_ne_zero (P : Place k F) (hf : f ≠ 0) :
    T.eval P f ≠ 0 ↔ -P.ord f = D P := by
  rw [eval, P.res_ne_zero_iff, and_iff_right (mul_ne_zero (T.ne P) hf), T.ord_mul P hf]
  omega

/-- Evaluation in a frame commutes with multiplication of a section by a base-field scalar. -/
theorem eval_smul (P : Place k F) (c : k) (hf : f ∈ space D) :
    T.eval P (c • f) = c * T.eval P f := by
  unfold eval
  rw [Algebra.smul_def, mul_left_comm, P.res_mul (P.reg_algebraMap _) (T.reg P hf),
    P.res_algebraMap]

/-- Evaluation in a frame commutes with finite sums of sections. -/
theorem eval_sum (P : Place k F) {ι : Type*} [Fintype ι] (f : ι → F) (hf : ∀ i, f i ∈ space D) :
    T.eval P (∑ i, f i) = ∑ i, T.eval P (f i) := by
  unfold eval
  rw [Finset.mul_sum]
  exact P.res_sum (fun i _ => T.reg P (hf i))

/-- At a place where the denominator has nonzero value in the frame, the ratio is regular
and its residue is the ratio of the two frame values. -/
theorem eval_ratio {P : Place k F} {g : F}
    (hf : f ∈ space D) (ne : T.eval P g ≠ 0) :
    P.Reg (f / g) ∧ P.res (f / g) = T.eval P f / T.eval P g := by
  have og := (P.res_ne_zero_iff.mp ne).2
  have r := T.reg P hf
  rw [← mul_div_mul_left _ _ (T.ne P)]
  refine ⟨?_, P.res_div r og.le⟩
  rw [div_eq_mul_inv]
  exact P.reg_mul r (P.reg_inv_iff.mpr og.le)

end Residues

section FiniteSupport

variable [FinitenessOfSupport.{u, v} k] [IsCurve k F]

open Filter in
/-- A nonzero function has nonzero value in the frame at all but finitely many places. -/
theorem eventually_eval (hf : f ≠ 0) :
    ∀ᶠ P : Place k F in cofinite, T.eval P f ≠ 0 := by
  have ho : ∀ᶠ P : Place k F in cofinite, P.ord f = 0 :=
    eventually_cofinite.mpr (FinitenessOfSupport.finite f)
  filter_upwards [ho, D.support.eventually_cofinite_notMem] with P hp hD
  rw [T.eval_ne_zero P hf, hp, Finsupp.notMem_support_iff.mp hD, neg_zero]

/-- If there are infinitely many places, a function has a nonzero frame value somewhere
exactly when it is nonzero. -/
theorem exists_eval_iff [Infinite (Place k F)] :
    (∃ P, T.eval P f ≠ 0) ↔ f ≠ 0 := by
  constructor
  · rintro ⟨P, h⟩ rfl
    exact h (T.eval_zero P)
  · intro h
    exact (T.eventually_eval h).exists

/-- If there are infinitely many places, only the zero function has zero frame value everywhere. -/
theorem all_zero_iff [Infinite (Place k F)] :
    (∀ P, T.eval P f = 0) ↔ f = 0 := by
  simpa using not_congr (T.exists_eval_iff (f := f))

end FiniteSupport
end Frame
end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
