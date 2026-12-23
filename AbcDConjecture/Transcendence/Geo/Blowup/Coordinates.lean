/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Ring.NonZeroDivisors

/-! # Coordinate substitutions for a blowup chart

In the chart indexed by `i`, multiply each of the other coordinates in the center by the
`i`th coordinate. This makes the ideal of the center principal. Divisibility detects whether a
tuple lifts, and the lift is unique if its `i`th coordinate is a non-zero-divisor.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors

namespace AbcDConjecture.AlgebraicGeometry.AffineSpace

variable {ι R A : Type*} (C : Set ι) (i : ι)

open scoped Classical in
/-- The `i`th blowup substitution for the tuple `z`. -/
def blowCoords [Mul R] (z : ι → R) (j : ι) : R :=
  if j ∈ C ∧ j ≠ i then z i * z j else z j

lemma blowCoords_mem [Mul R] (z : ι → R) {j : ι} (hj : j ∈ C) (hne : j ≠ i) :
    blowCoords C i z j = z i * z j := ite_eq_left ⟨hj, hne⟩

@[simp]
lemma blowCoords_self [Mul R] (z : ι → R) : blowCoords C i z i = z i :=
  ite_eq_right (fun h ↦ h.2 rfl)

lemma map_blowCoords [Mul R] [Mul A] {F : Type*} [FunLike F R A] [MulHomClass F R A]
    (φ : F) (z : ι → R) (j : ι) :
    φ (blowCoords C i z j) = blowCoords C i (φ ∘ z) j := by
  unfold blowCoords
  split
  · exact map_mul ..
  · rfl

lemma span_blowCoords [CommSemiring R] {i : ι} (hi : i ∈ C) (z : ι → R) :
    Ideal.span (Set.range fun j : C ↦ blowCoords C i z j.val) = Ideal.span {z i} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    change blowCoords _ _ _ j ∈ Ideal.span _
    rw [Ideal.mem_span_singleton]
    rcases eq_or_ne j i with rfl | hne
    · rw [blowCoords_self]
    · rw [blowCoords_mem _ _ _ hj hne]
      exact dvd_mul_right ..
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨⟨i, hi⟩, blowCoords_self ..⟩)

lemma exists_blowCoords [Semigroup R] (w : ι → R) (hw : ∀ j ∈ C, w i ∣ w j) :
    ∃ z, blowCoords C i z = w := by
  classical
  choose t ht using hw
  let z j := if h : j ∈ C ∧ j ≠ i then t j h.1 else w j
  have e : z i = w i := dite_eq_right (fun h ↦ h.2 rfl)
  refine ⟨z, funext fun j ↦ ?_⟩
  unfold blowCoords
  split
  · next hj => rw [e, show z j = _ from dite_eq_left hj]; exact (ht _ _).symm
  · exact dite_eq_right ‹_›

lemma blowCoords_unique [Ring R] {w z z' : ι → R} (hw : w i ∈ R⁰)
    (h : blowCoords C i z = w) (h' : blowCoords C i z' = w) :
    z = z' := by
  have ei : z i = w i := by rw [← h, blowCoords_self]
  have ei' : z' i = w i := by rw [← h', blowCoords_self]
  funext j
  have e := congrFun (h.trans h'.symm) j
  unfold blowCoords at e
  split at e
  · rw [ei, ei'] at e
    exact (mul_cancel_left_mem_nonZeroDivisors hw).mp e
  · exact e

end AbcDConjecture.AlgebraicGeometry.AffineSpace
