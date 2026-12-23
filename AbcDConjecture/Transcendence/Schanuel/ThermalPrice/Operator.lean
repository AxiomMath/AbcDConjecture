/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Schanuel.ThermalPrice.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr

/-!
# Euclidean and operator norm basics
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Schanuel.ThermalPrice

open Tensor
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

lemma eu_nonneg (x : X → ℂ) : 0 ≤ eu x := norm_nonneg _

@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero

@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)

@[fun_prop] lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop

lemma eu_sq (x : X → ℂ) : eu x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)

@[simp]
lemma eu_single [DecidableEq X] (i : X) (c : ℂ) : eu (Pi.single i c : X → ℂ) = ‖c‖ := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (norm_nonneg _), eu_sq, Finset.sum_eq_single i] <;> simp +contextual

@[simp]
lemma eu_conj (x : X → ℂ) : eu (conj ∘ x) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]; simp

lemma eu_comp_equiv (x : X → ℂ) (e : Y ≃ X) : eu (x ∘ e) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]
  exact e.sum_comp (fun i => ‖x i‖ ^ 2)

lemma op_iff [DecidableEq Y] (M : Matrix X Y ℂ) (b : ℝ) : Op M b ↔ ‖M‖ ≤ b := by
  constructor
  · rintro ⟨h, hm⟩
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ h (fun v => hm v.ofLp)
  · exact fun h => ⟨(norm_nonneg _).trans h, fun x =>
      (M.l2_opNorm_mulVec _).trans (mul_le_mul_of_nonneg_right h (eu_nonneg _))⟩

namespace Op
variable {M : Matrix X Y ℂ} {a b : ℝ}

lemma mono (h : Op M a) (hle : a ≤ b) : Op M b :=
  ⟨h.1.trans hle, fun x => (h.2 x).trans (mul_le_mul_of_nonneg_right hle (eu_nonneg x))⟩

lemma sq (h : Op M a) (x) : eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (eu_nonneg _) (h.2 x) 2

lemma of_sq (h : 0 ≤ a) (hm : ∀ x, eu (M *ᵥ x) ^ 2 ≤ a ^ 2 * eu x ^ 2) : Op M a :=
  ⟨h, fun x => (sq_le_sq₀ (eu_nonneg _) (mul_nonneg h (eu_nonneg _))).mp
    (by rw [mul_pow]; exact hm x)⟩

lemma one [DecidableEq X] : Op (1 : Matrix X X ℂ) 1 := ⟨zero_le_one, by simp⟩

lemma mul {N : Matrix Y Z ℂ} (h : Op M a) (g : Op N b) : Op (M * N) (a * b) := by
  classical
  rw [op_iff] at *
  exact (M.l2_opNorm_mul N).trans (mul_le_mul h g (norm_nonneg _) ((norm_nonneg _).trans h))

lemma sum (s : Finset I) {M : I → Matrix X Y ℂ} {a : I → ℝ} (h : ∀ i ∈ s, Op (M i) (a i)) :
    Op (∑ i ∈ s, M i) (∑ i ∈ s, a i) := by
  classical
  simp only [op_iff] at *
  exact norm_sum_le_of_le _ h

lemma diagonal [DecidableEq X] (x : X → ℂ) (hb : 0 ≤ b) (hx : ∀ i, ‖x i‖ ≤ b) :
    Op (Matrix.diagonal x) b := by
  rwa [op_iff, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hb]

lemma reindex (h : Op M a) (e : Z ≃ X) (f : W ≃ Y) : Op (M.submatrix e f) a := by
  refine ⟨h.1, fun x => ?_⟩
  have h' := h.2 (x ∘ f.symm)
  rw [eu_comp_equiv, ← eu_comp_equiv (M *ᵥ _) e] at h'
  rwa [Matrix.submatrix_mulVec_equiv]

end Op

omit [Fintype X] in
lemma kronecker_one_mulVec [DecidableEq Z] (M : Matrix X Y ℂ) (y : Y × Z → ℂ) (i : X) (j : Z) :
    ((M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ y) (i,j) = (M *ᵥ (fun k => y (k,j))) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

lemma Op.kronecker_one {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op (M ⊗ₖ (1 : Matrix Z Z ℂ)) a := by
  refine .of_sq h.1 fun y => ?_
  rw [eu_sq, Fintype.sum_prod_type_right, eu_sq, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [kronecker_one_mulVec]
  simpa only [eu_sq] using h.sq (fun k => y (k,j))

lemma Op.one_kronecker {M : Matrix X Y ℂ} {a : ℝ} [DecidableEq Z] (h : Op M a) :
    Op ((1 : Matrix Z Z ℂ) ⊗ₖ M) a := by
  convert (h.kronecker_one (Z := Z)).reindex (Equiv.prodComm Z X) (Equiv.prodComm Z Y) using 1
  ext; exact mul_comm ..

lemma Op.kronecker {M : Matrix X Y ℂ} {N : Matrix Z W ℂ} {a b : ℝ}
    (h : Op M a) (g : Op N b) :
    Op (M ⊗ₖ N) (a * b) := by
  classical
  simpa [← Matrix.mul_kronecker_mul] using h.kronecker_one.mul g.one_kronecker

end AbcDConjecture.Transcendence.Schanuel.ThermalPrice
