/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.DecoderProperties
public import AbcDConjecture.Transcendence.Eff.RealDefs
public import AbcDConjecture.Transcendence.Eff.MvPolynomial
import AbcDConjecture.Transcendence.Eff.Nonuniform

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Effective

open Function

@[effect] theorem eff_encodeRat : Eff encodeRat := by
  unfold encodeRat
  eff

@[effect] theorem eff_decodeRat : Eff decodeRat := by
  unfold decodeRat
  eff

@[effect] theorem eff_decodeCoeff : Eff decodeCoeff := by
  unfold decodeCoeff
  eff

@[effect] theorem eff_decodeAlg : Eff decodeAlg := by
  eff_intro z
  eff_use z
  · eff
  · rfl

@[effect] theorem eff_decodeComplex : Eff decodeComplex := by
  eff_intro z
  eff_use z
  · eff
  · rfl

@[effect] theorem can_enumerate_realAlg : Can (enumerate (algebraicClosure ℚ ℝ)) := by
  eff_enum decodeAlg
  · exact surjective_decodeAlg
  · eff
  · eff

@[effect] theorem can_enumerate_complexAlg : Can (enumerate qbar) := by
  eff_enum decodeComplex
  · exact surjective_decodeComplex
  · eff
  · eff

@[effect] theorem can_exact_re :
    Can (ALL z, exactC z ⟶ₑ exactR z.re) := by
  eff_intro z h
  eff_obtain l hl := h
  eff_use l.1
  · eff
  · rw [← hl]
    rfl

@[effect] theorem can_exact_im :
    Can (ALL z, exactC z ⟶ₑ exactR z.im) := by
  eff_intro z h
  eff_obtain l hl := h
  eff_use l.2
  · eff
  · rw [← hl]
    rfl

@[effect] theorem can_exact_mk :
    Can (ALL x y, exactR x ⟶ₑ exactR y ⟶ₑ exactC ⟨x,y⟩) := by
  eff_intro x y hx hy
  eff_obtain u hu := hx
  eff_obtain v hv := hy
  eff_use (u,v)
  · eff
  · rw [← hu, ← hv]
    rfl

@[effect] theorem eff_mkAlgComplex : Eff mkAlgComplex := by
  eff_intro (x,hx) (y,hy)
  eff_change exactC ⟨x,y⟩
  eff_apply can_exact_mk
  · eff_apply hx
  · eff_apply hy

/-! ## Multivariate polynomials -/

open MvPolynomial

@[effect] theorem can_decodePoly :
    Can (ALL (α : Type) (R : Type*) [CommSemiring R] [ERep α] [ERep R],
      semiringOps R ⟶ₑ getE (@decodePoly α R _)) := by
  unfold decodePoly
  eff

/-- Encode a polynomial, ensuring well-formedness of coefficients
and variable indices. -/
theorem can_encodePoly_good :
    Can (ALL (α : Type) (R : Type*) [CommSemiring R] [ERep α] [ERep R]
      (dec : α → R) (good : α → Prop) (n : ℕ),
      (INPUT r : R, FIND z, dec z = r ∧ good z) ⟶ₑ
      INPUT p : MvPolynomial (Fin n) R, FIND l : PolyCode α,
        decodePoly dec n l = p ∧ ∀ t ∈ l, good t.2 ∧ ∀ i ∈ t.1, i < n) := by
  eff_intro' α R dec good n +step
  eff_apply Mv.can_induction R (Fin n) _
  · eff_use []
    · eff
    · simp
  · eff_intro r
    eff_obtain z h := step r
    · eff
    eff_use [([],z)]
    · eff
    · simp [h]
  · eff_intro p q ih jj
    eff_obtain l hl := ih
    eff_obtain r hr := jj
    eff_use l ++ r
    · eff
    · refine ⟨by simp [hl, hr], ?_⟩
      exact fun t h => (List.mem_append.mp h).elim (hl.2 t) (hr.2 t)
  · eff_intro p i ih
    eff_obtain l hl := ih
    eff_use l.map fun t => (i.val :: t.1, t.2)
    · eff
    · refine ⟨by rw [decodePoly_mul_X, hl.1], ?_⟩
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      refine ⟨(hl.2 u hu).1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl|h
      · exact i.isLt
      exact (hl.2 u hu).2 j h

end AbcDConjecture.Transcendence.Effective
