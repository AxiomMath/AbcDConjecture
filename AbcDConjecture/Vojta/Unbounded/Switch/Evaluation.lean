/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Evaluation on bounded-height representatives

The representative sequences have bounded height and respect field operations and polynomial
evaluation eventually in the stage ultrafilter.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.Switch.Stage

open AbcDConjecture.Vojta.Geometry Filter

variable (s : Stage)

lemma ev_height (x : s.K) :
    ∃ C, ∀ᶠ i in s.u, NumberField.absLogHeight₁ (s.ev x i) ≤ C * s.H i :=
  s.inc_range.mp ⟨x, rfl⟩

lemma exists_ev (a : ∀ i, s.F i)
    (h : ∃ C, ∀ᶠ i in s.u, NumberField.absLogHeight₁ (a i) ≤ C * s.H i) :
    ∃ x : s.K, ∀ᶠ i in s.u, s.ev x i = a i := by
  obtain ⟨C, hc⟩ := h
  have g : ∃ x : s.K, s.inc x = Ultrafield.mk a := by
    refine s.inc_range.mpr ⟨C, ?_⟩
    filter_upwards [hc, Ultrafield.eventually_rep_mk s.u a] with i hi e
    rwa [e]
  obtain ⟨x, hx⟩ := g
  exact ⟨x, by simpa only [ev, hx] using Ultrafield.eventually_rep_mk s.u a⟩

@[simp] lemma mk_ev (x : s.K) :
    Ultrafield.mk (s.ev x) = s.inc x :=
  Ultrafield.mk_rep _

lemma ev_eq (x : s.K) (a : ∀ i, s.F i) :
    (∀ᶠ i in s.u, s.ev x i = a i) ↔ s.inc x = Ultrafield.mk a := by
  rw [← Ultrafield.mk_eq_mk, mk_ev]

lemma ev_ne_zero {x : s.K} (h : x ≠ 0) :
    ∀ᶠ i in s.u, s.ev x i ≠ 0 := by
  rwa [← Ultrafield.mk_ne_zero, mk_ev, map_ne_zero]

lemma ev_one : ∀ᶠ i in s.u,
    s.ev 1 i = 1 := by
  apply (s.ev_eq _ 1).mpr
  simp

lemma ev_add (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x + y) i = s.ev x i + s.ev y i := by
  apply (s.ev_eq _ (s.ev x + s.ev y)).mpr
  simp

lemma ev_sub (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x - y) i = s.ev x i - s.ev y i := by
  apply (s.ev_eq _ (s.ev x - s.ev y)).mpr
  simp

lemma ev_mul (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x * y) i = s.ev x i * s.ev y i := by
  apply (s.ev_eq _ (s.ev x * s.ev y)).mpr
  simp

lemma ev_div (x y : s.K) : ∀ᶠ i in s.u,
    s.ev (x / y) i = s.ev x i / s.ev y i := by
  apply (s.ev_eq _ (s.ev x / s.ev y)).mpr
  simp

lemma ev_pow (x : s.K) (n : ℕ) : ∀ᶠ i in s.u,
    s.ev (x ^ n) i = s.ev x i ^ n := by
  apply (s.ev_eq _ (s.ev x ^ n)).mpr
  simp

lemma ev_inv (x : s.K) : ∀ᶠ i in s.u,
    s.ev x⁻¹ i = (s.ev x i)⁻¹ := by
  apply (s.ev_eq _ (s.ev x)⁻¹).mpr
  simp

lemma ev_ratCast (q : ℚ) :
    ∀ᶠ i in s.u, s.ev q i = q := by
  rw [ev_eq, map_ratCast]
  exact (map_ratCast (Ultrafield.mk.comp (RingHom.pi (fun i => algebraMap ℚ (s.F i)))) q).symm

lemma ev_prod {α : Type} (t : Finset α) (x : α → s.K) :
    ∀ᶠ i in s.u, s.ev (∏ j ∈ t, x j) i = ∏ j ∈ t, s.ev (x j) i := by
  rw [ev_eq, show (fun i => ∏ j ∈ t, s.ev (x j) i) =
    ∏ j ∈ t, s.ev (x j) from by ext; simp]
  simp

lemma ev_sum {α : Type} (t : Finset α) (x : α → s.K) :
    ∀ᶠ i in s.u, s.ev (∑ j ∈ t, x j) i = ∑ j ∈ t, s.ev (x j) i := by
  rw [ev_eq, show (fun i => ∑ j ∈ t, s.ev (x j) i) =
    ∑ j ∈ t, s.ev (x j) from by ext; simp]
  simp

open MvPolynomial in
lemma ev_aeval_mv {α : Type} (x : α → s.K) (p : MvPolynomial α ℚ) :
    ∀ᶠ i in s.u, s.ev (aeval x p) i = aeval (fun j => s.ev (x j) i) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using s.ev_ratCast q
  | add p q hp hq =>
    simp only [map_add]
    filter_upwards [hp, hq, s.ev_add (aeval x p) (aeval x q)] with i a b e
    rwa [← a, ← b]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X]
    filter_upwards [hp, s.ev_mul (aeval x p) (x j)] with i a e
    rwa [← a]

end AbcDConjecture.Vojta.Unbounded.Switch.Stage
