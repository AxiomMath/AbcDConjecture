/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Transcendence.Eff.AlgDefs
public import AbcDConjecture.Transcendence.Eff.DecoderProperties
public import AbcDConjecture.Transcendence.Eff.External
public import AbcDConjecture.Transcendence.Eff.ExternalDefs
public import AbcDConjecture.Transcendence.Eff.GaloisSpec
public import AbcDConjecture.Transcendence.Eff.Nested
public import AbcDConjecture.Transcendence.Eff.RealDefs
public import AbcDConjecture.Transcendence.Eff.Search
public import AbcDConjecture.Transcendence.Geo.SA.EffBasic
public import AbcDConjecture.Transcendence.Geo.SA.EffDefs
public import AbcDConjecture.Transcendence.Geo.SA.EffEnum
public import AbcDConjecture.Transcendence.Geo.SA.EffPolynomial
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Exact real and complex arithmetic

* Equivalence of `exactR`/`exactC` and `esaC`.
* Exact computation in qbar via semialgebraic decision.

Exact real and complex arithmetic can be carried out using effective semialgebraic descriptions of
the operands and outputs.
-/

public section

namespace AbcDConjecture.Transcendence.Effective

section
variable [ESABase]

@[effect] theorem can_esa_describes :
    Can (INPUT z : AlgCode, esa z.describes) := by
  unfold AlgCode.describes
  esa_eff

@[effect] theorem can_esa_decodeAlg :
    Can (INPUT z, esaC (decodeAlg z : ℝ)) := by
  eff_intro z
  unfold esaC
  eff_apply esa.of_graph
  · esa_eff
  simp only [eq_comm (a := (decodeAlg z : ℝ)), decodeAlg_graph]
  unfold ExistsUnique
  esa_eff

theorem can_esa_of_exactR : Can (ALL x, exactR x ⟶ₑ esaC x) := by
  eff_intro x h
  eff_obtain z hz := h
  rw [← hz]
  esa_eff

theorem can_esa_of_exactC : Can (ALL z, exactC z ⟶ₑ esaC z) := by
  eff_intro z _
  eff_have := can_esa_of_exactR z.re
  · eff
  eff_have := can_esa_of_exactR z.im
  · eff
  eff_change esaC (⟨z.re,z.im⟩ : ℂ)
  esa_eff

@[effect] theorem can_esa_real_coe :
    Can (ALL K : IntermediateField ℚ ℝ, INPUT x : K, esaC (x : ℝ)) := by
  eff_intro K (x,hx)
  eff_apply can_esa_of_exactR
  eff_apply hx

@[effect] theorem can_esa_real_algebraMap :
    Can (ALL K : IntermediateField ℚ ℝ, INPUT x : K, esaC (algebraMap K ℝ x)) :=
  can_esa_real_coe

@[effect] theorem can_esa_real_val :
    Can (ALL K : IntermediateField ℚ ℝ, INPUT x : K, esaC (K.val x)) :=
  can_esa_real_coe

@[effect] theorem can_esa_complex_coe :
    Can (ALL K : IntermediateField ℚ ℂ, INPUT x : K, esaC (x : ℂ)) := by
  eff_intro K (x,hx)
  eff_apply can_esa_of_exactC
  eff_apply hx

@[effect] theorem can_esa_complex_algebraMap :
    Can (ALL K : IntermediateField ℚ ℂ, INPUT x : K, esaC (algebraMap K ℂ x)) :=
  can_esa_complex_coe

@[effect] theorem can_esa_complex_val :
    Can (ALL K : IntermediateField ℚ ℂ, INPUT x : K, esaC (K.val x)) :=
  can_esa_complex_coe

end

variable [ESATheory]

@[effect low] theorem can_exactR_of_esa :
    Can (ALL x, esaC x ⟶ₑ exactR x) := by
  eff_intro x _
  eff_search
  · have hx : x ∈ algebraicClosure ℚ ℝ :=
      mem_algebraicClosure_iff.mpr (can_esaC_real.mp (by eff_nested; esa_eff))
    obtain ⟨z,hz⟩ := surjective_decodeAlg ⟨x,hx⟩
    exact ⟨z, congrArg Subtype.val hz⟩
  · eff
  · eff_intro z
    eff_apply can_semi_of_decide
    eff_apply esa.decide
    esa_eff

@[effect low] theorem can_exactC_of_esa :
    Can (ALL z, esaC z ⟶ₑ exactC z) := by
  eff_intro z _
  eff_apply can_exact_mk z.re z.im
  · esa_eff
  · esa_eff

@[effect] theorem can_exact_fieldOps_real :
    Can (ALL K : IntermediateField ℚ ℝ, fieldOps K ∧ₑ decEqE K) := by
  eff_intro K
  eff_split
  · repeat' eff_split
    all_goals
      repeat eff_intro _
      eff_rep
      simp only [ZeroMemClass.coe_zero, IntermediateField.coe_add, OneMemClass.coe_one,
        IntermediateField.coe_mul, NegMemClass.coe_neg, IntermediateField.coe_inv]
      esa_eff
  · eff_intro x y
    rw [Subtype.ext_iff]
    eff_apply esa.decide
    esa_eff

@[effect] theorem can_exact_fieldOps_complex :
    Can (ALL K : IntermediateField ℚ ℂ, fieldOps K ∧ₑ decEqE K) := by
  eff_intro K
  eff_split
  · repeat' eff_split
    all_goals
      repeat eff_intro _
      eff_rep
      simp only [ZeroMemClass.coe_zero, IntermediateField.coe_add, OneMemClass.coe_one,
        IntermediateField.coe_mul, NegMemClass.coe_neg, IntermediateField.coe_inv]
      esa_eff
  · eff_intro x y
    rw [Subtype.ext_iff]
    eff_apply esa.decide
    esa_eff

omit [ESATheory] in
@[effect] theorem can_exactR_coe :
    Can (ALL K : IntermediateField ℚ ℝ, INPUT x : K, exactR x) := by
  eff_intro K (x,h)
  eff_apply h

omit [ESATheory] in
@[effect] theorem can_exactR_mk :
    Can (ALL (K : IntermediateField ℚ ℝ) (x : ℝ) (h : x ∈ K),
      exactR x ⟶ₑ getE (⟨x,h⟩ : K)) := by
  eff_intro K x h a
  eff_apply a

@[effect] theorem can_real_lt :
    Can (ALL K : IntermediateField ℚ ℝ, INPUT x y : K, getE (x < y)) := by
  eff_intro K x y
  eff_change getE ((x : ℝ) < y)
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_real_le :
    Can (ALL K : IntermediateField ℚ ℝ, INPUT x y : K, getE (x ≤ y)) := by
  eff_intro K x y
  eff_change getE ((x : ℝ) ≤ y)
  eff_apply esa.decide
  esa_eff

@[effect] theorem can_enumField_real : Can (enumField (algebraicClosure ℚ ℝ)) := by eff

@[effect] theorem can_enumField_complex : Can (enumField qbar) := by eff

theorem EnumQbar.assemblyStep : EnumQbar :=
  ⟨can_enumField_complex⟩

end AbcDConjecture.Transcendence.Effective
