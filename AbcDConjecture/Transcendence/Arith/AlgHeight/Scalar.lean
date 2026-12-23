/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Range
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-! # Comparison of scalar and affine heights -/

public section

namespace AbcDConjecture.Transcendence.Arith

open IntermediateField

/-- The absolute logarithmic height is the affine height of the one-entry family. Both heights
vanish on transcendental elements. -/
theorem absLogHeight₁_eq_affineHeight {K : Type*} [Field K] [CharZero K] (a : K) :
    NumberField.absLogHeight₁ a = affineHeight (fun _ : Unit ↦ a) := by
  classical
  let u (i : Option Unit) := i.elim 1 (fun _ ↦ a)
  have hu : adjoin ℚ (Set.range u) = ℚ⟮a⟯ := by
    apply le_antisymm
    · refine adjoin_le_iff.mpr ?_
      rintro _ ⟨(_ | _), rfl⟩
      · exact one_mem _
      · exact mem_adjoin_simple_self ℚ a
    · refine adjoin_le_iff.mpr ?_
      rw [Set.singleton_subset_iff]
      exact subset_adjoin ℚ _ ⟨some (), rfl⟩
  have haff (F : IntermediateField ℚ K) (hF : adjoin ℚ (Set.range u) = F) (ha : a ∈ F) :
      affineHeight (fun _ : Unit ↦ a) =
        if h : NumberField F then
          letI := h
          Height.logHeight₁ (⟨a, ha⟩ : F) / Module.finrank ℚ F
        else 0 := by
    subst F
    unfold affineHeight projectiveHeight
    by_cases h : NumberField (adjoin ℚ (Set.range u))
    · rw [dite_eq_left (And.intro (Set.finite_range u) h), dite_eq_left h]
      let e : Option Unit ≃ Fin 2 :=
        ⟨fun i ↦ i.elim 1 (fun _ ↦ 0), ![some (), none], by rintro (_ | _) <;> rfl,
          fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j) i⟩
      rw [Height.logHeight₁_eq_logHeight, ← Height.logHeight_comp_equiv e]
      refine congrArg (fun x : Option Unit → adjoin ℚ (Set.range u) ↦
        Height.logHeight x / jointDegree u) ?_
      funext i
      cases i <;> exact Subtype.ext rfl
    · rw [dite_eq_right (fun h' ↦ h h'.2), dite_eq_right h]
  rw [haff _ hu (mem_adjoin_simple_self ℚ a), NumberField.absLogHeight₁,
    NumberField.absMulHeight₁]
  by_cases ha : IsIntegral ℚ a
  · let : FiniteDimensional ℚ ℚ⟮a⟯ := adjoin.finiteDimensional ha
    have hF : NumberField ℚ⟮a⟯ := {}
    rw [dite_eq_left ha, dite_eq_left hF, Real.log_rpow (Height.mulHeight₁_pos _),
      Height.logHeight₁_eq_log_mulHeight₁, div_eq_mul_inv, mul_comm]
    rfl
  · have hF : ¬NumberField ℚ⟮a⟯ := fun h ↦
      ha ((AdjoinSimple.isIntegral_gen ℚ a).mp (Algebra.IsIntegral.isIntegral _))
    rw [dite_eq_right ha, dite_eq_right hF, Real.log_one]

end AbcDConjecture.Transcendence.Arith
