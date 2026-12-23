/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Places
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FinCases

/-! # Remark 6.2: unbounded heights on a nonempty open part of a curve -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Transcendence.Arith (projectiveHeight projectiveHeight_eq projectiveHeight_map)
open Vojta.Unbounded.Four
open Filter

private lemma finite_locus_inter_closed (s : Curve) {Z : Set (Fin 2 → qbar)}
    (hZ : Closed Z) (hproper : ¬ locus s.poly ⊆ Z) : (locus s.poly ∩ Z).Finite := by
  obtain ⟨x, hx, hxZ⟩ := Set.not_subset.mp hproper
  obtain ⟨ps, hps⟩ := hZ
  have hnot : ¬ ∀ p ∈ ps, MvPolynomial.eval x p = 0 := by
    intro h
    apply hxZ
    rw [hps]
    exact ⟨hx.1, h⟩
  simp only [not_forall] at hnot
  obtain ⟨p, hp, hpx⟩ := hnot
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  let chart (P : Place qbar s.Fn) : Fin 2 → qbar := P.res ∘ s.χ
  have hne : ∀ᶠ P in cofinite, MvPolynomial.eval (chart P) p ≠ 0 := by
    rw [← not_frequently, s.frequently_res_iff]
    exact fun hd ↦ hpx (locus_subset_of_dvd hd hx).2
  have hgood : ∀ᶠ P in cofinite,
      P.res ∘ s.f = coords (chart P) ∧ MvPolynomial.eval (chart P) p ≠ 0 :=
    (s.eventually_res.mono fun _ h ↦ h.2).and hne
  refine ((eventually_cofinite.mp hgood).image
    (fun P ↦ ![P.res (s.f 1), P.res (s.f 2)])).subset ?_
  rintro y ⟨hy, hyZ⟩
  obtain ⟨P, hP⟩ := s.exists_lift hy
  refine ⟨P, ?_, ?_⟩
  · intro h
    have eq : chart P = y := by
      have hcoords := h.1.symm.trans hP
      funext i
      fin_cases i
      · exact congrFun hcoords 1
      · exact congrFun hcoords 2
    rw [hps] at hyZ
    apply h.2
    rw [eq]
    exact hyZ.2 p hp
  · funext i
    fin_cases i
    · exact congrFun hP 1
    · exact congrFun hP 2

private lemma finite_bounded_height (E : IntermediateField ℚ qbar) [NumberField E] (B : ℝ) :
    {x : Fin 2 → qbar | (∀ i, coords x i ∈ E) ∧ projectiveHeight (coords x) ≤ B}.Finite := by
  let d : ℝ := Module.finrank ℚ E
  let j : Fin 2 → Fin 4 := ![1, 2]
  have hfinite : {z : Fin 2 → E | ∀ i, Height.logHeight₁ (z i) ≤ B * d}.Finite :=
    Set.Finite.pi' fun _ ↦ NumberField.finite_setOfPred_logHeight₁_le E (B * d)
  refine (hfinite.image (fun z i ↦ (z i : qbar))).subset ?_
  rintro x ⟨hx, hB⟩
  let y (k : Fin 4) : E := ⟨coords x k, hx k⟩
  have hy0 : y 0 = 1 := Subtype.ext rfl
  have hh : projectiveHeight (coords x) = Height.logHeight y / d := by
    change projectiveHeight (fun k ↦ E.val (y k)) = _
    rw [projectiveHeight_map, projectiveHeight_eq (Set.finite_range _)]
  have hd : 0 < d := Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := E))
  have hy := (div_le_iff₀ hd).mp (hh ▸ hB)
  refine ⟨y ∘ j, ?_, ?_⟩
  · intro i
    change Height.logHeight₁ (y (j i)) ≤ B * d
    have hpair : y ∘ ![j i, 0] = ![y (j i), 1] := by
      funext k
      fin_cases k
      · rfl
      · exact hy0
    rw [Height.logHeight₁_eq_logHeight, ← hpair]
    exact (Height.logHeight_comp_le _ y).trans hy
  · funext i
    fin_cases i <;> rfl

/-- For §6 Remark 6.2, removing a proper closed subset from a curve with infinitely many
points over a fixed number field leaves points of arbitrarily large height over that field. -/
public theorem exists_large_height_off_closed (E : IntermediateField ℚ qbar) [NumberField E]
    (s : Curve) (hinf : {x ∈ locus s.poly | ∀ i, coords x i ∈ E}.Infinite)
    {Z : Set (Fin 2 → qbar)} (hZ : Closed Z) (hproper : ¬ locus s.poly ⊆ Z) (B : ℝ) :
    ∃ x ∈ locus s.poly, x ∉ Z ∧ (∀ i, coords x i ∈ E) ∧ B < projectiveHeight (coords x) := by
  obtain ⟨x, ⟨hx, hxE⟩, hbad⟩ :=
    (hinf.sdiff ((finite_locus_inter_closed s hZ hproper).union
      (finite_bounded_height E B))).nonempty
  exact ⟨x, hx, fun hxZ ↦ hbad (Or.inl ⟨hx, hxZ⟩), hxE,
    lt_of_not_ge fun hle ↦ hbad (Or.inr ⟨hxE, hle⟩)⟩

end AbcDConjecture.Images
