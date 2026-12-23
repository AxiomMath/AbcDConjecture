/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ImageField
public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Transcendence.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.ABC.Curve.HomogeneousEvaluation
import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Vojta.Unbounded.HigherAbc.Dehomogenization
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FinCases

/-! # Plane components in the consequence following Lemma 5.1 -/

public section

namespace AbcDConjecture.Identities

open AbcDConjecture.Transcendence (qbar)

/-- Chart formulation of the component assertion following Lemma 5.1. In the chart `x₁ = 1`,
the normalized irreducible image equation is a factor of the nonzero chart polynomial. This detects
components whose generic point is on the chart. -/
@[expose]
def IsPlaneComponent (x : Fin 4 → Polynomial qbar) (P : MvPolynomial (Fin 3) ℚ) : Prop :=
  let Q : MvPolynomial (Fin 2) qbar := MvPolynomial.aeval ![1, MvPolynomial.X 0, MvPolynomial.X 1] P
  let a := algebraMap (Polynomial qbar) (RatFunc qbar)
  Q ≠ 0 ∧ ∃ S : MvPolynomial (Fin 2) qbar, Irreducible S ∧ MonomialOrder.lex.leadingCoeff S = 1 ∧
    MvPolynomial.vanishingIdeal qbar {![a (x 2) / a (x 1), a (x 3) / a (x 1)]} =
      Ideal.span {S} ∧ S ∣ Q

open MvPolynomial

/-- For the consequence following Lemma 5.1, containment of a nonconstant four-term relation in
a plane equation makes its image equation an irreducible factor, not merely a polynomial vanishing
at some points. -/
theorem isPlaneComponent_of_aeval {f : Fin 4 → Polynomial qbar}
    (hf : IsNonconstantPolynomialRelation f) {P : MvPolynomial (Fin 3) ℚ} (hP : P ≠ 0)
    (hhom : P.IsHomogeneous P.totalDegree) (h : MvPolynomial.aeval (fun i ↦ f i.succ) P = 0) :
    IsPlaneComponent f P := by
  let Q : MvPolynomial (Fin 2) qbar := aeval ![1, X 0, X 1] P
  have hchart (E : Type) [Field E] [Algebra qbar E] [CharZero E] [IsScalarTower ℚ qbar E]
      (z : Fin 2 → E) : aeval z Q = aeval (Fin.cons 1 z) P := by
    let ev : MvPolynomial (Fin 2) qbar →ₐ[ℚ] E := (aeval z).restrictScalars ℚ
    change ev (aeval ![1, X 0, X 1] P) = _
    rw [comp_aeval_apply]
    refine congrArg (fun v : Fin 3 → E ↦ aeval v P) (funext fun i ↦ ?_)
    fin_cases i <;> simp [ev]
    rfl
  obtain ⟨q, hq, _, hslice⟩ := Vojta.Unbounded.HigherAbc.slice (m := 2) (by decide) hP hhom
  have hQ : Q = map (algebraMap ℚ qbar) q := by
    apply MvPolynomial.funext
    intro z
    calc
      eval z Q = aeval (Fin.cons 1 z) P := hchart qbar z
      _ = aeval z q := (hslice qbar (Fin.cons 1 z) (Fin.cons_zero _ _)).symm
      _ = eval z (map (algebraMap ℚ qbar) q) := by rw [eval_map, aeval_def]
  have hQne : Q ≠ 0 := by
    rw [hQ]
    intro hz
    exact hq (map_injective _ (algebraMap ℚ qbar).injective (hz.trans (map_zero _).symm))
  let a := algebraMap (Polynomial qbar) (RatFunc qbar)
  let y : Fin 2 → RatFunc qbar := ![a (f 2) / a (f 1), a (f 3) / a (f 1)]
  have ha : a (f 1) ≠ 0 := RatFunc.algebraMap_ne_zero (hf.1 1)
  have hy : Fin.cons 1 y = (a (f 1))⁻¹ • (fun i : Fin 3 ↦ a (f i.succ)) := by
    funext i
    fin_cases i
    · change 1 = (a (f 1))⁻¹ * a (f 1)
      exact (inv_mul_cancel₀ ha).symm
    · change a (f 2) / a (f 1) = (a (f 1))⁻¹ * a (f 2)
      rw [div_eq_mul_inv, mul_comm]
    · change a (f 3) / a (f 1) = (a (f 1))⁻¹ * a (f 3)
      rw [div_eq_mul_inv, mul_comm]
  have hzero : aeval (fun i : Fin 3 ↦ a (f i.succ)) P = 0 := by
    change aeval (a ∘ (fun i : Fin 3 ↦ f i.succ)) P = 0
    rw [aeval_algebraMap_apply, h, map_zero]
  have hmem : Q ∈ vanishingIdeal qbar {y} := by
    rw [mem_vanishingIdeal_singleton_iff, hchart (RatFunc qbar), hy,
      ABC.Curve.aeval_smul hhom, hzero, mul_zero]
  let e := finRotate 4
  have he : IsNonconstantPolynomialRelation (f ∘ e) := by
    refine ⟨fun i ↦ hf.1 (e i), (Equiv.sum_comp e f).trans hf.2.1, ?_, ?_⟩
    · intro t
      obtain ⟨i, hi⟩ := hf.2.2.1 t
      exact ⟨e.symm i, by simpa [Function.comp_def] using hi⟩
    · rintro ⟨p, hp⟩
      exact hf.2.2.2 ⟨p, fun i ↦ by simpa [Function.comp_def] using hp (e.symm i)⟩
  obtain ⟨s, hs, -⟩ := Plane.image_field (f ∘ e) he
  have hy' : (fun i : Fin 2 ↦ a ((f ∘ e) i.succ.castSucc) / a ((f ∘ e) 0)) = y := by
    funext i
    fin_cases i <;> rfl
  change vanishingIdeal qbar {fun i : Fin 2 ↦ a ((f ∘ e) i.succ.castSucc) / a ((f ∘ e) 0)} =
    Ideal.span {s.poly} at hs
  rw [hy'] at hs
  refine ⟨hQne, s.poly, s.valid.irr, s.valid.monic, hs, Ideal.mem_span_singleton.mp ?_⟩
  rwa [← hs]

end AbcDConjecture.Identities
