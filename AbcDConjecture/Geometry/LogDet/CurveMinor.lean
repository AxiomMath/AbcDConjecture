/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.Rows
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Derivation.Basic
import AbcDConjecture.Geometry.LogDet.FieldCoordinates
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.FieldSimp

/-! # Parameter derivatives and local bounds for normalized curve minors -/

public section

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four
open scoped BigOperators IntermediateField IntermediateField.algebraAdjoinAdjoin

universe u v

variable {k : Type u} {F : Type v} {H : Type*} [Field k] [Field F] [Algebra k F]

/-- Differentiation in a transcendental parameter generates the curve's space of derivations,
and its constants are exactly the elements coming from the ground field. -/
theorem exists_parameter_derivation_with_constants [CharZero k] [IsAlgClosed k] [IsCurve k F]
    {t : F} (ht : Transcendental k t) :
    ∃ D : Derivation k F F, D t = 1 ∧ (∀ E : Derivation k F F, E = (E t) • D) ∧
      ∀ z, D z = 0 → z ∈ Set.range (algebraMap k F) := by
  let p : Fin 1 → F := fun _ ↦ t
  have hp : Set.range p = {t} := by simp [p]
  have hnc := nonconstant_iff_transcendental.mpr ht
  let : Module.Finite k⟮t⟯ F := hnc.finite
  have hpi : AlgebraicIndependent k p := (algebraicIndependent_singleton_iff 0).mpr ht
  have hpt : IsTranscendenceBasis k p := by
    apply hpi.isTranscendenceBasis_iff_isAlgebraic.mpr
    rw [hp, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  obtain ⟨b, hb, hconst⟩ := field_coordinates p hpt (fun _ ↦ hnc.ne_zero)
  let L := t⁻¹ • b.coord 0
  let D := L.compDer (KaehlerDifferential.D k F)
  have hdt : KaehlerDifferential.D k F t = t • b 0 := by
    rw [hb, smul_smul]
    change _ = (t * t⁻¹) • _
    rw [mul_inv_cancel₀ hnc.ne_zero, one_smul]
  have hD : D t = 1 := by
    change t⁻¹ * b.coord 0 (KaehlerDifferential.D k F t) = 1
    rw [hdt, map_smul]
    simp [hnc.ne_zero]
  refine ⟨D, hD, ?_, ?_⟩
  · intro E
    have hL : E.liftKaehlerDifferential = (E t) • L := by
      apply b.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      calc
        E.liftKaehlerDifferential (b 0) = t⁻¹ * E t := by
          rw [hb, map_smul, Derivation.liftKaehlerDifferential_comp_D]
          rfl
        _ = ((E t) • L) (b 0) := by simp [L, smul_eq_mul, mul_comm]
    ext z
    have e := LinearMap.congr_fun hL (KaehlerDifferential.D k F z)
    rwa [Derivation.liftKaehlerDifferential_comp_D] at e
  · intro z hz
    apply hconst z
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change t⁻¹ * b.repr (KaehlerDifferential.D k F z) 0 = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hnc.ne_zero)

/-- A row for a constant derivation family is an ordinary iterate multiplied by its
constant coefficient. -/
theorem row_const_derivation {J : Type*} (D : Derivation k F F) (y : J → F) (c : J → k)
    (w : List H) (i : J) : row (fun _ : H ↦ D) y c w i = c i • D^[w.length] (y i) := by
  unfold row
  congr 1
  induction w with
  | nil => rfl
  | cons _ w ih => rw [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]

variable {n : ℕ}

/-- A signed minor divided by the product of all the coordinates, including the omitted one. -/
noncomputable def minorQuotient (D : H → Derivation k F F) (x : Fin (n + 1) → F)
    (c : Fin n → Fin (n + 1) → k) (w : Fin n → List H) (v : Fin (n + 1)) : F :=
  minor D x c w v / ∏ i, x i

/-- Under projective normalization by `x v` and a change of derivation by `h`, the minor
quotient gains one order of `x v` and the total row length times the order of `h`. -/
theorem ord_normalized_minorQuotient (P : Place k F) {x : Fin (n + 1) → F}
    (hx : ∀ i, x i ≠ 0) (D : H → Derivation k F F) (c : Fin n → Fin (n + 1) → k)
    (w : Fin n → List H) (hminor : minor D x c w 0 ≠ 0) (v : Fin (n + 1))
    {h : F} (hh : h ≠ 0)
    (hscale : minor (fun j ↦ h • D j) ((x v)⁻¹ • x) c w v =
      (x v)⁻¹ ^ n * h ^ (∑ a, (w a).length) * minor D x c w 0) :
    let y := fun i ↦ x i / x v
    minor (fun j ↦ h • D j) y c w v ≠ 0 ∧
      P.ord (minorQuotient (fun j ↦ h • D j) y c w v) =
        P.ord (x v) + ((∑ a, (w a).length : ℕ) : ℤ) * P.ord h +
          P.ord (minorQuotient D x c w 0) := by
  classical
  let b := (x v)⁻¹
  have hb : b ≠ 0 := inv_ne_zero (hx v)
  have hprod0 : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hx i)
  have hy : (fun i ↦ x i / x v) = b • x := by
    funext i
    simp [b, div_eq_mul_inv, smul_eq_mul, mul_comm]
  have hprod : (∏ i, (b • x) i) = b ^ (n + 1) * ∏ i, x i := by
    simp [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  change minor (fun j ↦ h • D j) (fun i ↦ x i / x v) c w v ≠ 0 ∧ _
  have hm : minor (fun j ↦ h • D j) (b • x) c w v ≠ 0 := by
    rw [hscale]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hh)) hminor
  refine ⟨hy ▸ hm, ?_⟩
  have hquot : minorQuotient (fun j ↦ h • D j) (fun i ↦ x i / x v) c w v =
      x v * (h ^ (∑ a, (w a).length) * minorQuotient D x c w 0) := by
    rw [hy, minorQuotient, hscale, hprod, pow_succ, minorQuotient]
    change b ^ n * h ^ (∑ a, (w a).length) * minor D x c w 0 /
      (b ^ n * b * ∏ i, x i) = _
    have he : x v * b = 1 := mul_inv_cancel₀ (hx v)
    field_simp [pow_ne_zero n hb, hb, hprod0]
    rw [mul_comm b, he]
  have hQ : minorQuotient D x c w 0 ≠ 0 := div_ne_zero hminor hprod0
  rw [hquot, P.ord_mul (hx v) (mul_ne_zero (pow_ne_zero _ hh) hQ),
    P.ord_mul (pow_ne_zero _ hh) hQ, P.ord_pow, add_assoc]

private theorem ord_prod {ι : Type*} (P : Place k F) (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : P.ord (∏ i ∈ s, f i) = ∑ i ∈ s, P.ord (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, P.ord_mul (hf i (Finset.mem_insert_self i s))
      (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- Lower bounds on column orders yield a bound on the quotient after factoring out elements
of those orders. Zero entries have no effect on the column bounds. -/
theorem le_ord_minorQuotient_of_columns (P : Place k F) (D : H → Derivation k F F)
    {y : Fin (n + 1) → F} (hy : ∀ i, y i ≠ 0) (c : Fin n → Fin (n + 1) → k)
    (w : Fin n → List H) {v : Fin (n + 1)} (hminor : minor D y c w v ≠ 0)
    (b : Fin (n + 1) → ℤ) (hbv : b v = 0)
    (hb : ∀ a j, row D y (c a) (w a) j = 0 ∨ b j ≤ P.ord (row D y (c a) (w a) j)) :
    ∑ j, (b j - P.ord (y j)) ≤ P.ord (minorQuotient D y c w v) := by
  classical
  choose g hg hgo using fun j : Fin n ↦ P.exists_ord_eq (b (v.succAbove j))
  let A : Matrix (Fin n) (Fin n) F := Matrix.of fun a j ↦ row D y (c a) (w a) (v.succAbove j)
  let B : Matrix (Fin n) (Fin n) P.O := Matrix.of fun a j ↦
    ⟨A a j / g j, by
      change P.Reg (A a j / g j)
      by_cases hz : A a j = 0
      · simp [hz]
      · rw [P.reg_div_iff hz (hg j), hgo]
        exact (hb a (v.succAbove j)).resolve_left hz⟩
  let f : P.O →+* F := P.O.val.toRingHom
  have hA : A = f.mapMatrix B * Matrix.diagonal g := by
    ext a j
    rw [Matrix.mul_diagonal]
    exact (div_mul_cancel₀ (A a j) (hg j)).symm
  have hfac : minor D y c w v = f ((-1 : P.O) ^ v.val * B.det) * ∏ j, g j := by
    change (-1 : F) ^ v.val * A.det = _
    rw [hA, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det, mul_assoc]
  have hgprod : (∏ j, g j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hg j)
  have hcoef : f ((-1 : P.O) ^ v.val * B.det) ≠ 0 := by
    intro e
    exact hminor (by rw [hfac, e, zero_mul])
  have hcoefreg : P.Reg (f ((-1 : P.O) ^ v.val * B.det)) :=
    ((-1 : P.O) ^ v.val * B.det).property
  have hprod0 : (∏ j, y j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hy j)
  rw [minorQuotient, P.ord_div hminor hprod0, ord_prod P _ _ (fun j _ ↦ hy j),
    hfac, P.ord_mul hcoef hgprod, ord_prod P _ _ (fun j _ ↦ hg j), Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun j _ ↦ hgo j), Fin.sum_univ_succAbove b v, hbv, zero_add]
  exact sub_le_sub_right (le_add_of_nonneg_left hcoefreg) _

/-- Sum order bounds for a principal quotient: its finitely supported divisor contributes
zero to the degree. -/
theorem deg_le_of_local_orders [CharZero k] [IsAlgClosed k] [IsCurve k F]
    (L C E : Divisor k F) (T : ℤ) (Q : F)
    (h : ∀ P, L P ≤ T * C P + E P + P.ord Q) : deg L ≤ T * deg C + deg E := by
  let : DivisorTheory.{u, v} k := FunctionField.divisorTheory
  have hle : L ≤ T • C + E + divs Q := by
    intro P
    simpa [zsmul_eq_mul] using h P
  simpa [zsmul_eq_mul] using deg_mono hle

/-- The divisor giving coefficient one to each point of a finite set. -/
noncomputable def placeCountDivisor (s : Set (Place k F)) (hs : s.Finite) : Divisor k F :=
  ∑ P ∈ hs.toFinset, Finsupp.single P 1

@[simp] theorem placeCountDivisor_apply (s : Set (Place k F)) (hs : s.Finite) (P : Place k F)
    [Decidable (P ∈ s)] : placeCountDivisor s hs P = if P ∈ s then 1 else 0 := by
  classical
  simp [placeCountDivisor, Finsupp.single_apply]

@[simp] theorem deg_placeCountDivisor (s : Set (Place k F)) (hs : s.Finite) :
    deg (placeCountDivisor s hs) = (s.ncard : ℤ) := by
  classical
  simp [placeCountDivisor, ← Set.ncard_eq_toFinset_card s hs]

end AbcDConjecture.LogDet
