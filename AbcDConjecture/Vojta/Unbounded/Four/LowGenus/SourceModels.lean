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
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Classification
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.ClassificationStatement
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.CubicChart
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.FirstOrderTest
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
public import Mathlib.Data.Fin.VecNotation
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.SourceFields
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Finsupp.Single
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Realizing the sources of the low-genus test

A model relates geometric places to the line or Weierstrass point codes. A model can be built
from the normalization or by realizing the source equation in an abstract function field.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open AbcDConjecture.Transcendence (qbar)
open scoped IntermediateField

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- A realization of the source coordinates with their pole orders and coded points. -/
public structure Model (O : Place k F) (g : ℕ) (a b : k) where
  /-- The equation is one of the admissible source types. -/
  source : Source g a b
  /-- The function field has the specified genus. -/
  genus_eq : genus k F = g
  /-- The first affine coordinate. -/
  x : F
  /-- The second affine coordinate, zero in genus zero. -/
  y : F
  /-- The valid monomials have the claimed leading orders. -/
  leading (j : ℕ) : Valid g j → Leading O j (term g j x y)
  /-- The first coordinate is regular away from the origin. -/
  reg_x {P} : P ≠ O → P.Reg x
  /-- The second coordinate is regular away from the origin. -/
  reg_y {P} : P ≠ O → P.Reg y
  /-- The residues of the affine coordinates satisfy the source equation. -/
  eqn {P} : P ≠ O →
    (if g = 0 then P.res y = 0 else (P.res y) ^ 2 = (P.res x) ^ 3 + a * P.res x + b)
  /-- Every affine point of the source is represented by some place. -/
  lift {u v} : (if g = 0 then v = 0 else v ^ 2 = u ^ 3 + a * u + b) →
    ∃ P, P ≠ O ∧ P.res x = u ∧ P.res y = v
  /-- Distinct affine places have distinct residue coordinates. -/
  inj {P Q} : P ≠ O → Q ≠ O → P.res x = Q.res x → P.res y = Q.res y → P = Q

section

variable {O : Place k F} {g : ℕ} {a b : k}
  [RiemannRochBounds.{u, v} k] [IsCurve k F]

private def line [IsAlgClosed k] (a b : k) {x : F} (h : Leading O 1 x) : Model O 0 a b where
  source := .inl rfl
  genus_eq := h.genus_zero
  x := x
  y := 0
  leading n _ := by simpa [term] using h.pow n
  reg_x := h.reg
  reg_y _ := Place.reg_zero _
  eqn _ := by simp
  lift {u v} e := by
    obtain ⟨P, p, hp⟩ := h.exists_res (by decide) u
    have he := (ite_eq_left rfl).mp e
    exact ⟨P, p, hp, by simp [he]⟩
  inj p q e _ := h.injective_one p q e

/-- Only a genus-zero model can have a function whose unique pole is simple. -/
public theorem Model.valid_of_leading (M : Model O g a b) {n : ℕ} {z : F}
    (h : Leading O n z) : Valid g n := by
  by_cases e : n = 1
  · subst n
    exact .inl (M.genus_eq.symm.trans h.genus_zero)
  · exact .inr e

end

section

variable {F : Type v} [Field F] [Algebra qbar F] [IsCurve qbar F]
  [RiemannRochBounds.{0, v} qbar] {O : Place qbar F} {g : ℕ} {a b : qbar}

/-- A cubic chart gives a genus-one source model. -/
@[expose] public def CubicChart.model (s : CubicChart O) : Model O 1 s.a s.b where
  source := .inr ⟨rfl, s.smooth⟩
  genus_eq := s.genus_one
  x := s.x
  y := s.y
  leading _ h := s.leading_term (h.resolve_left (by decide))
  reg_x := s.leading_x.reg
  reg_y := s.leading_y.reg
  eqn p := (ite_eq_right (by decide : (1 : ℕ) ≠ 0)).mpr (s.res_equation p)
  lift h := s.exists_res _ _ ((ite_eq_right (by decide : (1 : ℕ) ≠ 0)).mp h)
  inj := s.res_injective

/-- Every genus-zero or genus-one function field has a source model at a chosen place. -/
public theorem exists_model (h : g ≤ 1) (hg : genus qbar F = g) (O : Place qbar F) :
    ∃ a b, Nonempty (Model O g a b) := by
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · obtain ⟨x, hx⟩ := exists_line hg O
    exact ⟨0, 0, ⟨line _ _ hx⟩⟩
  · obtain ⟨s⟩ := exists_chart hg O
    exact ⟨_, _, ⟨s.model⟩⟩

end

open Polynomial in
private lemma cubic_poles [FinitenessOfSupport.{u, v} k] [IsCurve k F] {a b : k} {x y : F}
    (eq : y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b) (P : Place k F) :
    2 * poles y P = 3 * poles x P := by
  let p := X ^ 3 + Polynomial.C a * X + Polynomial.C b
  have eq' : y ^ 2 = aeval x p := by simpa [p] using eq
  have hd : p.natDegree = 3 := by
    simpa [p] using (natDegree_cubic (b := (0 : k)) (c := a) (d := b) one_ne_zero)
  have h := congrArg (fun z ↦ poles z P) eq'
  rw [poles_pow, poles_aeval, hd] at h
  simpa using h

private lemma cubic_model {F : Type v} [Field F] [Algebra qbar F] [IsCurve qbar F]
    [RiemannRochBounds.{0, v} qbar] {a b : qbar} {x y : F}
    (sm : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (eq : y ^ 2 = x ^ 3 + algebraMap qbar F a * x + algebraMap qbar F b)
    (hx : Nonconstant qbar x) (hd : fdeg (k := qbar) x ≤ 2) :
    ∃ O : Place qbar F, Nonempty (Model O 1 a b) := by
  obtain ⟨O, ho⟩ := hx.exists_pole
  have low : O.ord x ≤ -2 := by
    have h := cubic_poles eq O
    rw [poles_apply_of_neg ho] at h
    omega
  have px := (Leading.of_degree (n := 2) low hd (by decide)).poles_eq
  have py : poles y = Finsupp.single O 3 := by
    classical
    refine Finsupp.ext fun P ↦ ?_
    have h := cubic_poles eq P
    rw [px, Finsupp.single_apply] at h
    rw [Finsupp.single_apply]
    split_ifs at h ⊢ <;> omega
  let s : CubicChart O := ⟨a, b, sm, x, y, eq, px, py⟩
  exact ⟨O, ⟨s.model⟩⟩

private lemma isCurve {x : F} (hx : Nonconstant k x) (h : 1 ≤ Module.finrank k⟮x⟯ F) :
    IsCurve k F :=
  ⟨x, hx, Module.finite_of_finrank_pos h⟩

/-- Every admissible source over `qbar` is realized by some curve function field. -/
public theorem Source.realize [RiemannRochBounds.{0, 0} qbar] {g : ℕ} {a b : qbar}
    (h : Source g a b) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra qbar F) (_ : IsCurve qbar F)
      (O : Place qbar F), Nonempty (Model O g a b) := by
  rcases h with rfl | ⟨rfl, sm⟩
  · obtain ⟨F, _, _, x, hx, hr⟩ := exists_line_field qbar
    change Nonconstant qbar x at hx
    have := isCurve hx hr.ge
    obtain ⟨O, ho⟩ := hx.exists_pole
    have lead : Leading O 1 x := .of_degree (by omega) (hx.fdeg_eq.trans hr).le (by decide)
    exact ⟨F, _, _, this, O, ⟨line a b lead⟩⟩
  · obtain ⟨F, _, _, x, y, hx, eq, lo, hi⟩ := exists_cubic_field a b
    change Nonconstant qbar x at hx
    have := isCurve hx lo
    exact ⟨F, _, _, this, cubic_model sm eq hx (hx.fdeg_eq.trans_le hi)⟩

namespace Model

variable {O : Place k F} {g : ℕ} {a b : k} (M : Model O g a b)

open Classical in
/-- The point code corresponding to a place. -/
@[expose] public def point (P : Place k F) : Fin 3 → k :=
  if P = O then 0 else ![1, P.res M.x, P.res M.y]

/-- The on-source condition recognizes exactly the point codes of places. -/
public lemma on_iff (q : Fin 3 → k) : On g a b q ↔ ∃ P, M.point P = q := by
  constructor
  · rintro (rfl | ⟨q0, eq⟩)
    · exact ⟨O, by simp [point]⟩
    obtain ⟨P, p, x, y⟩ := M.lift eq
    refine ⟨P, ?_⟩
    rw [point, ite_eq_right p]
    funext i
    fin_cases i
    · exact q0.symm
    · exact x
    · exact y
  · rintro ⟨P, rfl⟩
    unfold point
    split
    · exact .inl rfl
    · exact .inr ⟨rfl, M.eqn (by assumption)⟩

/-- Point codes distinguish places. -/
public lemma point_inj : Function.Injective M.point := by
  intro P Q e
  unfold point at e
  split_ifs at e with p q q
  · exact p.trans q.symm
  · exact (zero_ne_one (α := k) (congrFun e 0)).elim
  · exact (zero_ne_one (α := k) (congrFun e.symm 0)).elim
  · exact M.inj p q (congrFun e 1) (congrFun e 2)

end Model
end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
