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
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.SourceModels
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.LocalFrames
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Sections
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.Cofinite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Function-field witnesses for the first-order test

A witness consists of four functions presenting a curve map with specified line divisor
and marked-place count. Local frames compare such witnesses with the test's pointwise
conditions when the line divisor is a multiple of the origin.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open Filter
open Finsupp (single)
open scoped BigOperators

universe u v

/-- The first two affine coordinates in the chart where the first homogeneous coordinate
is nonzero. -/
@[expose] public def ratios {F : Type v} [Field F] (f : Fin 4 → F) : Fin 2 → F :=
  ![f 1 / f 0, f 2 / f 0]

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- Four nonzero coordinate functions with their prescribed line divisor and mark count. -/
public structure Witness (D : Divisor k F) (r : ℕ) (p : MvPolynomial (Fin 2) k)
    (f : Fin 4 → F) : Prop where
  /-- No coordinate vanishes identically. -/
  ne (i) : f i ≠ 0
  /-- The line divisor is the prescribed divisor. -/
  line : lineDiv k f = D
  /-- The four coordinates sum to zero. -/
  sum : ∑ i, f i = 0
  /-- The ratios solve the plane equation. -/
  eqn : MvPolynomial.aeval (ratios f) p = 0
  /-- The number of marked places is the prescribed count. -/
  count : (marks k f).ncard = r

variable {D : Divisor k F} {r : ℕ} {p : MvPolynomial (Fin 2) k} {f : Fin 4 → F}

private lemma marks_shift (ne : ∀ i, f i ≠ 0) {x : F} (hx : x ≠ 0) :
    marks k (fun i ↦ f i / x) = marks k f := by
  unfold marks
  simp [Place.ord_div _ (ne _) hx]

variable [IsCurve k F] [FinitenessOfSupport.{u, v} k]

private lemma line_shift (ne : ∀ i, f i ≠ 0) {x : F} (hx : x ≠ 0) :
    lineDiv k (fun i ↦ f i / x) = divs x + lineDiv k f := by
  apply eq_of_forall_ge_iff
  intro E
  rw [add_comm, ← le_sub_iff_add_le, lineDiv_le_iff, lineDiv_le_iff]
  refine forall_congr' (fun i ↦ ?_)
  rw [le_sub_iff_add_le, divs_div (ne i) hx, sub_eq_add_neg, neg_add, neg_neg]

/-- Dividing all coordinates by a nonzero function shifts the line divisor by its divisor
without changing the ratios or the marks. -/
public lemma Witness.shift (h : Witness D r p f) {x : F} (hx : x ≠ 0) :
    Witness (divs x + D) r p (fun i ↦ f i / x) where
  ne i := div_ne_zero (h.ne i) hx
  line := by rw [line_shift h.ne hx, h.line]
  sum := by rw [← Finset.sum_div, h.sum, zero_div]
  eqn := by simpa only [ratios, div_div_div_cancel_right₀ hx] using h.eqn
  count := by rw [marks_shift h.ne hx, h.count]

private lemma Witness.mem (h : Witness D r p f) (i) : f i ∈ space D := by
  rw [← h.line, mem_space (h.ne i)]
  intro P
  have := neg_ord_le_lineDiv f P i
  omega

namespace Frame

variable (T : Frame D)

private lemma line_iff
    (hf : ∀ i, f i ∈ space D) (ne : ∀ i, f i ≠ 0) :
    lineDiv k f = D ↔ ∀ P, ∃ i, T.eval P (f i) ≠ 0 := by
  simp only [T.eval_ne_zero _ (ne _)]
  constructor
  · rintro rfl
    exact fun P ↦ exists_neg_ord_eq_lineDiv f P
  · intro h
    refine Finsupp.ext fun P ↦ le_antisymm ?_ ?_
    · obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv f P
      have := (mem_space (ne i)).mp (hf i) P
      omega
    · obtain ⟨i, hi⟩ := h P
      rw [← hi]
      exact neg_ord_le_lineDiv f P i

private lemma mem_marks
    (ne : ∀ i, f i ≠ 0) (hline : lineDiv k f = D) (P : Place k F) :
    P ∈ marks k f ↔ ∃ i, T.eval P (f i) = 0 := by
  subst D
  rw [mem_marks_iff]
  exact exists_congr fun i ↦
    (lt_iff_le_and_ne.trans (and_iff_right (neg_ord_le_lineDiv f P i))).trans
      (not_iff_comm.mp (T.eval_ne_zero P (ne i)))

private lemma res_poly (hf : ∀ i, f i ∈ space D) (P) (ne : T.eval P (f 0) ≠ 0) :
    P.res (MvPolynomial.aeval (ratios f) p) =
      MvPolynomial.eval (ratios (T.eval P ∘ f)) p := by
  rw [P.res_mv]
  · congr 2
    funext i
    fin_cases i
    · exact (T.eval_ratio (hf 1) ne).2
    · exact (T.eval_ratio (hf 2) ne).2
  · intro i
    fin_cases i <;> exact (T.eval_ratio (hf _) ne).1

private lemma eqn_iff [Infinite (Place k F)] (hf : ∀ i, f i ∈ space D) (ne : f 0 ≠ 0) :
    MvPolynomial.aeval (ratios f) p = 0 ↔
      ∀ P, T.eval P (f 0) ≠ 0 → MvPolynomial.eval (ratios (T.eval P ∘ f)) p = 0 := by
  constructor
  · intro h P hp
    rw [← T.res_poly hf P hp, h, P.res_zero]
  · intro h
    by_contra nz
    obtain ⟨P, hp, nzP⟩ := ((T.eventually_eval ne).and (eventually_res_ne_zero nz)).exists
    exact nzP ((T.res_poly hf P hp).trans (h P hp))

end Frame

private lemma enumerate_iff {α : Type*} {s : Set α} (hs : s.Finite) (w : α → Prop)
    (hw : ∀ x, x ∈ s ↔ w x) :
    s.ncard = r ↔ ∃ v : Fin r → α, Function.Injective v ∧ ∀ x, (∃ j, v j = x) ↔ w x := by
  simp only [← hw, ← Set.mem_range, ← Set.ext_iff]
  constructor
  · intro hr
    have := hs.to_subtype
    let e := (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq s).trans hr)).symm
    refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, ?_⟩
    simp [Set.range_comp]
  · rintro ⟨v, hv, rfl⟩
    rw [Set.ncard_range_of_injective hv, Nat.card_fin]

namespace Model

variable {O : Place k F} {g : ℕ} {a b : k} (M : Model O g a b)

section

variable (T : Frame D) (evFn : Fin 4 → (Fin 3 → k) → k)

private lemma count_iff
    (hev : ∀ i P, evFn i (M.point P) = T.eval P (f i))
    (ne : ∀ i, f i ≠ 0) (hline : lineDiv k f = D) :
    (marks k f).ncard = r ↔
      ∃ mark : Fin r → Fin 3 → k, Function.Injective mark ∧
        ∀ q, (∃ j, mark j = q) ↔ On g a b q ∧ ∃ i, evFn i q = 0 := by
  rw [← Set.ncard_image_of_injective _ M.point_inj]
  apply enumerate_iff ((marks_finite f).image _)
  intro q
  rw [M.on_iff]
  constructor
  · rintro ⟨P, hp, rfl⟩
    refine ⟨⟨P, rfl⟩, ?_⟩
    simpa only [hev, ← T.mem_marks ne hline] using hp
  · rintro ⟨⟨P, rfl⟩, h⟩
    simp only [hev, ← T.mem_marks ne hline] at h
    exact ⟨P, h, rfl⟩

omit [IsCurve k F] [FinitenessOfSupport.{u, v} k] in
private lemma forall_on (w : (Fin 3 → k) → Prop) :
    (∀ q, On g a b q → w q) ↔ ∀ P, w (M.point P) := by
  simp only [M.on_iff]
  constructor
  · exact fun h P ↦ h _ ⟨P, rfl⟩
  · rintro h _ ⟨P, rfl⟩
    exact h P

omit [IsCurve k F] [FinitenessOfSupport.{u, v} k] in
private lemma exists_on (w : (Fin 3 → k) → Prop) :
    (∃ q, On g a b q ∧ w q) ↔ ∃ P, w (M.point P) := by
  simpa using not_congr (M.forall_on (fun q ↦ ¬w q))

private lemma witness_iff [Infinite (Place k F)]
    (hev : ∀ i P, evFn i (M.point P) = T.eval P (f i))
    (hf : ∀ i, f i ∈ space D) :
    Witness D r p f ↔ Conditions (On g a b) r p evFn := by
  simp only [Conditions, M.forall_on, M.exists_on, hev,
    ← T.eval_sum _ _ hf, T.all_zero_iff, T.exists_eval_iff]
  constructor
  · intro h
    exact ⟨h.sum, (T.line_iff hf h.ne).mp h.line, h.ne,
      (T.eqn_iff hf (h.ne 0)).mp h.eqn, (M.count_iff T evFn hev h.ne h.line).mp h.count⟩
  · rintro ⟨sum, free, ne, eqn, mark⟩
    have hline := (T.line_iff hf ne).mpr free
    exact ⟨ne, hline, sum, (T.eqn_iff hf (ne 0)).mpr eqn,
      (M.count_iff T evFn hev ne hline).mpr mark⟩

end

omit [FinitenessOfSupport.{u, v} k] in
include M in
/-- Existence of a witness with line divisor `m` times the origin is detected by the test
on the source model. -/
public lemma exists_witness_iff [RiemannRochBounds.{u, v} k] [IsAlgClosed k] {m : ℕ} :
    (∃ f, Witness (single O (m : ℤ)) r p f) ↔
      ∃ s : Fin 4 → Fin (m + 1) → k, Conditions (On g a b) r p (fun i ↦ ev g (s i)) := by
  obtain ⟨T, hev⟩ := M.exists_frame m
  have step (s : Fin 4 → Fin (m + 1) → k) :
      Witness (single O (m : ℤ)) r p (fun i ↦ M.sectionFn (s i)) ↔
        Conditions (On g a b) r p (fun i ↦ ev g (s i)) :=
    M.witness_iff T _ (fun _ P ↦ (hev P _).symm) (fun _ ↦ M.section_mem _)
  simp only [← step]
  constructor
  · rintro ⟨f, h⟩
    choose s hs using fun i ↦ M.exists_section (h.mem i)
    exact ⟨s, by simpa only [hs]⟩
  · rintro ⟨_, h⟩
    exact ⟨_, h⟩

end Model
end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
