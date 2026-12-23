/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Shared.PolyAction.Basic
public import AbcDConjecture.Transcendence.Shared.PolyAction.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Mv
import AbcDConjecture.Transcendence.Exponential.RR.SpanCost
import AbcDConjecture.Transcendence.PolyAction.Span
import AbcDConjecture.Transcendence.Shared.PolyAction.Coords
import AbcDConjecture.Transcendence.Shared.Rank
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Small generators

When there are at least as many monomials through degree `m` as the field degree, there is a tuple
of small integral elements whose monomial values span the field. `generators` expresses this span
by an invertible matrix of conjugates.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial AbcDConjecture.Transcendence.PolyAction
open scoped Matrix

variable {ι κ : Type*} {m : ℕ}

/-- Columns: chosen monomials. Rows: chosen points. -/
@[expose] public def evalMat {R : Type*} [CommMonoid R] (idx : κ → Mon ι m)
    (z : κ → ι → R) : Matrix κ κ R :=
  Matrix.of fun i j => monoEval (idx j).val (z i)

variable [Finite ι] [Fintype κ] [DecidableEq κ]

lemma exists_evalMat {K : Type*} [Field K] [Infinite K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) :
    ∃ (idx : κ → Mon ι m) (z : κ → ι → K), (evalMat idx z).det ≠ 0 := by
  classical
  obtain ⟨x, _, b, hb⟩ := exists_basis_evalVec (d := m)
    (s := (Set.univ : Set (ι → K))) (by rw [Set.image_univ, span_evalVec])
  let A := Matrix.of fun i => evalVec m (x i)
  have hA : IsUnit A := by
    apply Matrix.linearIndependent_row_iff_isUnit.mp
    exact (show b = A.row from funext hb) ▸ b.linearIndependent
  rw [← A.rank_of_isUnit hA] at h
  obtain ⟨rows, cols, hdet⟩ := A.exists_submatrix_det_ne_zero h
  exact ⟨cols, x ∘ rows, hdet⟩

lemma grid {K : Type*} [Field K] [CharZero K] (f : MvPolynomial ι K) (hf : f ≠ 0) :
    ∃ x : ι → ℕ, (∀ i, x i ≤ f.totalDegree) ∧ eval (fun i => (x i : K)) f ≠ 0 := by
  by_contra! h
  let g := (Finset.range (f.totalDegree + 1)).map (⟨_, Nat.cast_injective⟩ : ℕ ↪ K)
  refine hf (eq_zero_of_eval_zero_at_prod_finset f (fun _ => g) ?_ ?_)
  · simpa [g] using degreeOf_le_totalDegree f
  · intro x hx
    choose y hy he using fun i => Finset.mem_map.mp (hx i)
    rw [← funext he]
    exact h y (fun i => by simpa using hy i)

/-- For an invertible matrix the evaluation determinant is nonzero at some tuple of small integer
linear combinations of its columns. -/
lemma specialize_evalMat {K : Type*} [Field K] [CharZero K]
    (h : Fintype.card κ ≤ Fintype.card (Mon ι m)) (A : Matrix κ κ K) (hA : IsUnit A) :
    ∃ (idx : κ → Mon ι m) (x : ι × κ → ℕ), (∀ i, x i ≤ Fintype.card κ * m) ∧
      IsUnit (evalMat idx fun i t => ∑ j, A i j * x (t, j)) := by
  obtain ⟨idx, z, hz⟩ := exists_evalMat (K := K) h
  let coords i (t : ι) := ∑ j, C (A i j) * X (t, j)
  have deg i t : (coords i t).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul ..).trans (by simp)
  let f := (evalMat idx coords).det
  have degf : f.totalDegree ≤ Fintype.card κ * m := by
    have entry (i j : κ) : ((evalMat idx coords i j).totalDegree : ℝ) ≤ m := by
      apply Nat.cast_le.mpr
      refine (totalDegree_monoEval_le (deg i) _).trans ?_
      rw [mul_one]
      exact (idx j).le
    exact_mod_cast AbcDConjecture.Transcendence.Arith.cast_totalDegree_det_le entry
  have ev (x : ι × κ → K) :
      eval x f = (evalMat idx fun i t => ∑ j, A i j * x (t, j)).det := by
    unfold f
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [evalMat, map_monoEval, coords]
  have ne : f ≠ 0 := by
    intro hf
    choose y hy using fun t => Matrix.mulVec_surjective_iff_isUnit.mpr hA (fun i => z i t)
    have he : (fun i t => ∑ j, A i j * y t j) = z :=
      funext fun i => funext fun t => congrFun (hy t) i
    apply hz
    rw [← he, ← ev (fun p => y p.1 p.2), hf, map_zero]
  obtain ⟨x, hx, hf⟩ := grid f ne
  refine ⟨idx, x, fun i => (hx i).trans degf, (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [ev] at hf
  exact isUnit_iff_ne_zero.mpr hf

open NumberField

variable (L : Type*) [Field L] [NumberField L]

local notation "d" => Module.finrank ℚ L

/-- Evaluating at conjugates of small integral generators gives a basis.
Assumes enough monomials through degree `m`. -/
public lemma generators (h : d ≤ Fintype.card (Mon ι m)) :
    ∃ b : ι → 𝓞 L,
      (∀ t, ∀ v : InfinitePlace L, v (b t : L) ≤ d * (64 * rootDiscr L * (d * (m : ℝ)))) ∧
      ∃ (σ : Fin d → (𝓞 L →+* ℂ)) (idx : Fin d → Mon ι m),
        IsUnit (evalMat idx fun i t => σ i (b t)) := by
  obtain ⟨ω, hω⟩ := AbcDConjecture.Transcendence.Exponential.RR.K.SpanCost.small_basis L
  let e : Fin d ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, Fintype.card_fin])
  let A := (Algebra.embeddingsMatrixReindex ℚ ℂ ω e)ᵀ
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
      ← pow_ne_zero_iff two_ne_zero, ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two,
      map_ne_zero]
    exact Algebra.discr_not_zero_of_basis ℚ ω
  obtain ⟨idx, x, hx, heval⟩ := specialize_evalMat (ι := ι) (m := m) (by simpa using h) A hA
  let ω' : Fin d → 𝓞 L := fun j => ⟨ω j, (hω j).1⟩
  let b (t : ι) := ∑ j, ω' j * x (t, j)
  have hb t : algebraMap (𝓞 L) L (b t) = ∑ j, ω j * x (t, j) := by
    simp only [b, map_sum, map_mul, map_natCast]
    rfl
  refine ⟨b, ?_, fun i => (e i).toRingHom.comp (algebraMap (𝓞 L) L), idx, ?_⟩
  · intro t v
    change v (algebraMap _ _ _) ≤ _
    rw [hb]
    refine (v.val.sum_le ..).trans ?_
    have step j : v (ω j * x (t, j)) ≤ 64 * rootDiscr L * (d * (m : ℝ)) := by
      rw [map_mul, InfinitePlace.map_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg v _) |>.trans
        (mul_le_mul_of_nonneg_right ((hω j).2 v) (by positivity))
      exact_mod_cast show x (t, j) ≤ d * m by simpa using hx (t, j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using!
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => step j)
  · simp only [RingHom.comp_apply, hb, map_sum, map_mul, map_natCast]
    exact heval

end AbcDConjecture.Vojta.Unbounded.LinearForms.Encoding
