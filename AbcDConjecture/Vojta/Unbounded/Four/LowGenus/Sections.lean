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
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.LocalFrames
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.SourceModels
public import Mathlib.Data.Finsupp.Single
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Section coefficients for a low-genus model

The allowed monomials span the Riemann space with poles only at the origin. Local frames
identify evaluation of sections, including at infinity, with the first-order test.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Model

open Finsupp (single)
open scoped BigOperators

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {O : Place k F} {g : ℕ} {a b : k} (M : Model O g a b) {m : ℕ}

open Classical in
private def basisFn (j : ℕ) : F :=
  if Valid g j then term g j M.x M.y else 0

private lemma basis_mem (j : Fin (m + 1)) :
    M.basisFn j ∈ space (single O (m : ℤ)) := by
  unfold basisFn
  split
  · rename_i h
    exact below_iff.mp ((M.leading _ h).toBelow.mono (Nat.le_of_lt_succ j.isLt))
  · exact zero_mem _

/-- The function represented by a tuple of section coefficients. -/
public def sectionFn (s : Fin (m + 1) → k) : F :=
  ∑ j, s j • M.basisFn j

/-- Every coefficient tuple represents a section for `m` times the origin. -/
public lemma section_mem (s : Fin (m + 1) → k) :
    M.sectionFn s ∈ space (single O (m : ℤ)) :=
  Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ (s j) (M.basis_mem j))

section

variable [RiemannRochBounds.{u, v} k] [IsCurve k F] [IsAlgClosed k]

/-- A submodule containing the valid monomials contains every section with the given pole bound. -/
public lemma spans (S : Submodule k F)
    (h : ∀ j ≤ m, Valid g j → term g j M.x M.y ∈ S)
    {f : F} (hf : Below O m f) : f ∈ S := by
  induction m generalizing f with
  | zero =>
    obtain ⟨c, rfl⟩ := constant_of_reg hf.reg_all
    have h1 : (1 : F) ∈ S := by
      simpa [term] using h 0 le_rfl (.inr (by decide))
    simpa [Algebra.smul_def] using S.smul_mem c h1
  | succ n ih =>
    specialize @ih (fun j l ↦ h j (Nat.le_succ_of_le l))
    by_cases lead : Leading O (n + 1) f
    · have hvalid := M.valid_of_leading lead
      obtain ⟨c, hc⟩ := hf.cancel (M.leading _ hvalid)
      rw [← Algebra.smul_def] at hc
      simpa using S.add_mem (ih hc) (S.smul_mem c (h _ le_rfl hvalid))
    · exact ih (hf.drop lead)

/-- Every section for `m` times the origin has a coefficient presentation. -/
public lemma exists_section {f : F} (hf : f ∈ space (single O (m : ℤ))) :
    ∃ s : Fin (m + 1) → k, M.sectionFn s = f := by
  classical
  apply (Submodule.mem_span_range_iff_exists_fun k
    (v := fun j : Fin (m + 1) ↦ M.basisFn j)).mp
  refine M.spans _ ?_ (below_iff.mpr hf)
  intro j l hvalid
  exact Submodule.subset_span ⟨⟨j, Nat.lt_succ_of_le l⟩, ite_eq_left hvalid⟩

end

private lemma frame_exists (m : ℕ) :
    ∃ T : Frame (single O (m : ℤ)), (∀ P, P ≠ O → T.u P = 1) ∧
      (Valid g m → T.u O * term g m M.x M.y = 1) := by
  classical
  obtain ⟨z, ne, ord, norm⟩ :
      ∃ z, z ≠ 0 ∧ O.ord z = m ∧ (Valid g m → z * term g m M.x M.y = 1) := by
    by_cases hvalid : Valid g m
    · have lead := M.leading _ hvalid
      exact ⟨_, inv_ne_zero lead.ne, by rw [O.ord_inv, lead.ord, neg_neg],
        fun _ ↦ inv_mul_cancel₀ lead.ne⟩
    · obtain ⟨z, z0, zo⟩ := O.exists_ord_eq m
      exact ⟨z, z0, zo, fun h ↦ (hvalid h).elim⟩
  let T : Frame (single O (m : ℤ)) := {
    u P := if O = P then z else 1
    ne P := by
      split
      · exact ne
      · exact one_ne_zero
    ord P := by
      rw [Finsupp.single_apply]
      split
      · subst P
        exact ord
      · exact P.ord_one }
  exact ⟨T, fun _ p ↦ ite_eq_right (Ne.symm p), by simpa [T]⟩

variable [PlaceTheory.{u, v} k] [IsCurve k F]

private lemma eval_basis (T : Frame (single O (m : ℤ)))
    (aff : ∀ P, P ≠ O → T.u P = 1)
    (norm : Valid g m → T.u O * term g m M.x M.y = 1)
    (P : Place k F) (j : ℕ) :
    T.eval P (M.basisFn j) = wt g m j (M.point P) := by
  classical
  by_cases hvalid : Valid g j
  · rw [basisFn, ite_eq_left hvalid, wt, ite_eq_left hvalid]
    by_cases p : P = O
    · subst P
      rw [point, ite_eq_left rfl, ite_eq_left (by rfl)]
      split
      · subst j
        rw [Frame.eval, norm hvalid, O.res_one]
      · have lead := M.leading _ hvalid
        by_contra ne
        have := (T.eval_ne_zero O lead.ne).mp ne
        rw [lead.ord, Finsupp.single_eq_same] at this
        omega
    · rw [point, ite_eq_right p, ite_eq_right (by simp), Frame.eval, aff P p, one_mul]
      change _ = term g j (P.res M.x) (P.res M.y)
      unfold term
      split
      · rw [P.res_pow]
      split
      · rw [P.res_pow]
      · rw [P.res_mul (P.reg_pow (M.reg_x p) _) (M.reg_y p), P.res_pow]
  · rw [basisFn, ite_eq_right hvalid, wt, ite_eq_right hvalid, T.eval_zero]

/-- There are local frames in which section evaluation agrees with the first-order rule. -/
public lemma exists_frame (m : ℕ) :
    ∃ T : Frame (single O (m : ℤ)), ∀ P (s : Fin (m + 1) → k),
      T.eval P (M.sectionFn s) = ev g s (M.point P) := by
  obtain ⟨T, aff, norm⟩ := M.frame_exists m
  refine ⟨T, fun P s ↦ ?_⟩
  rw [sectionFn, T.eval_sum, ev]
  · apply Finset.sum_congr rfl
    intro j _
    rw [T.eval_smul P _ (M.basis_mem j), M.eval_basis T aff norm]
  · exact fun j ↦ Submodule.smul_mem _ _ (M.basis_mem j)

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Model
