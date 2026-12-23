/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Corvaja.CurveIdeals
public import Mathlib.Basic.Complex.Basic
import AbcDConjecture.Corvaja.FiniteAbove
import AbcDConjecture.Corvaja.ForcedEquation
import AbcDConjecture.Corvaja.PowerMarks
import AbcDConjecture.Corvaja.Specialize
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Corvaja and Zannier's mixed-degree finiteness theorem -/

namespace AbcDConjecture.Corvaja

open MvPolynomial Vojta.Unbounded.Four
open Transcendence (qbar)

/-- The substitution of the two negative powers into a rational polynomial. -/
private noncomputable def signedPower (a : ℕ) :
    MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval fun i => -(X i ^ a)

private theorem signedPower_injective {a : ℕ} (ha : 0 < a) :
    Function.Injective (signedPower a) := by
  let N : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval fun i => -X i
  have hNN : N.comp N = AlgHom.id ℚ _ := by
    rw [aeval_unique (N.comp N), ← aeval_X_left]
    congr 1
    funext i
    simp [N, Function.comp_def]
  have hN : Function.Injective N := by
    apply Function.LeftInverse.injective (g := N)
    intro p
    exact DFunLike.congr_fun hNN p
  have hcomp : (expand a).comp N = signedPower a := by
    rw [aeval_unique ((expand a).comp N)]
    unfold signedPower
    congr 1
    funext i
    simp [N, Function.comp_def]
  rw [← hcomp]
  exact (expand_injective ha).comp hN

private theorem aeval_signedPower {F : Type} [Field F] [CharZero F]
    (x y : F) (a : ℕ) (Q : MvPolynomial (Fin 2) ℚ) :
    aeval ![x, y] (signedPower a Q) = aeval ![-(x ^ a), -(y ^ a)] Q := by
  let t : Fin 2 → F := ![x, y]
  change (aeval (R := ℚ) t).toRingHom (aeval (fun i => -(X i ^ a)) Q) = _
  rw [map_aeval]
  have hcoeff : (aeval (R := ℚ) t).toRingHom.comp
      (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)) = algebraMap ℚ F :=
    RingHom.ext fun r => RingHom.map_rat_algebraMap _ r
  have hargs : (fun i => (aeval (R := ℚ) t).toRingHom (-(X i ^ a))) = ![-(x ^ a), -(y ^ a)] := by
    funext i
    fin_cases i <;> simp [t]
  rw [hcoeff, hargs, aeval_eq_eval₂Hom]

private theorem aeval_rat_map {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    (t : Fin 2 → F) (Q : MvPolynomial (Fin 2) ℚ) :
    aeval t (map (algebraMap ℚ ℂ) Q) = aeval t Q := by
  rw [aeval_def, eval₂_map, aeval_def]
  congr 1
  exact RingHom.ext fun r => RingHom.map_rat_algebraMap _ r

private theorem exists_nonconstant_coordinate {k F : Type} [Field k] [Field F] [Algebra k F]
    [IsCurve k F] {n : ℕ} (w : Fin n → F)
    (hw : IntermediateField.adjoin k (Set.range w) = ⊤) : ∃ i, Nonconstant k (w i) := by
  by_contra! h
  have hbot : IntermediateField.adjoin k (Set.range w) = ⊥ := by
    apply IntermediateField.adjoin_eq_bot_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.mem_bot.mpr (not_not.mp (h i))
  obtain ⟨x, hx, -⟩ := IsCurve.exists_nonconstant_finite (k := k) (F := F)
  apply hx
  apply IntermediateField.mem_bot.mp
  rw [← hbot, hw]
  trivial

private theorem nonconstant_triple {k F : Type} [Field k] [Field F] [Algebra k F]
    {w : Fin 3 → F} {j : Fin 3} (h : Nonconstant k (w j)) :
    Nonconstant k (w 0) ∨ Nonconstant k (w 1) ∨ Nonconstant k (w 2) := by
  fin_cases j
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The affine surface in the Corvaja–Zannier result cited in Remark 8.2 has only
finitely many integral curves of geometric genus at most one, as distinct embedded curves
over the complex numbers. -/
public theorem mixed_surface
    {a c : ℕ} (ha : 10000 ≤ a) (hc : 2 ≤ c) :
    (curveIdeals (k := ℂ) (n := 3) (X 0 ^ a + X 1 ^ a + X 2 ^ c - 1) 1).Finite := by
  classical
  have ha₀ : 0 < a := by omega
  have hc₀ : 0 < c := by omega
  obtain ⟨Q, hQ, hforced⟩ := forced_equation (b := 3 / 2) (by norm_num)
  have haR : (10000 : ℝ) ≤ a := by exact_mod_cast ha
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have h₁ : (4 : ℝ) / a ≤ 4 / 10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) haR
  have h₂ : (1 : ℝ) / c ≤ 1 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hcR
  have hcoef : (3 / 2 : ℝ) * (4 / (a : ℝ) + 1 / (c : ℝ)) < 1 := by
    linarith only [h₁, h₂]
  -- Apply the uniform equation on curves over the algebraic numbers.
  have halg (L : Type) [Field L] [CharZero L] [Algebra qbar L] [IsCurve qbar L]
      (x y z : L) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
      (he : x ^ a + y ^ a + z ^ c = 1) (hg : genus qbar L ≤ 1)
      (hn : Nonconstant qbar x ∨ Nonconstant qbar y ∨ Nonconstant qbar z) :
      aeval ![-(x ^ a), -(y ^ a)] Q = 0 := by
    let f : Fin 4 → L := ![1, -(x ^ a), -(y ^ a), -(z ^ c)]
    let H : ℤ := deg (lineDiv qbar f)
    let r : ℝ := (marks qbar f).ncard
    have ⟨hr, hpos⟩ := power_marks (k := qbar) ha₀ hc₀ hx hy hz he
    have hH : 0 < H := hpos hn
    have hHR : 0 < (H : ℝ) := by exact_mod_cast hH
    have hgR : (genus qbar L : ℝ) ≤ 1 := by exact_mod_cast hg
    have hineq : (3 / 2 : ℝ) * (2 * (genus qbar L : ℝ) - 2 + r) ≤ H := by
      calc
        _ ≤ (3 / 2 : ℝ) * r := by linarith
        _ ≤ (3 / 2 : ℝ) * ((4 / (a : ℝ) + 1 / (c : ℝ)) * H) :=
          mul_le_mul_of_nonneg_left hr (by norm_num)
        _ = ((3 / 2 : ℝ) * (4 / (a : ℝ) + 1 / (c : ℝ))) * H := (mul_assoc _ _ _).symm
        _ ≤ (H : ℝ) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef.le hHR.le
    have hf : ∀ i, f i ≠ 0 := by
      intro i
      fin_cases i
      · exact one_ne_zero
      · exact neg_ne_zero.mpr (pow_ne_zero _ hx)
      · exact neg_ne_zero.mpr (pow_ne_zero _ hy)
      · exact neg_ne_zero.mpr (pow_ne_zero _ hz)
    have hlast : -1 - -(x ^ a) - -(y ^ a) = -(z ^ c) := by
      rw [← he]
      abel
    exact hforced L (-(x ^ a)) (-(y ^ a)) (by rw [hlast]; exact hf)
      (by rw [hlast]; exact hH) hg (by rw [hlast]; exact hineq)
  -- A rational system of tests would transfer any counterexample to the algebraic numbers.
  let S := signedPower a Q
  let T : MvPolynomial (Fin 3) ℚ := rename Fin.castSucc S
  have htest (F : Type) [Field F] [CharZero F] (w : Fin 3 → F) :
      aeval w T = aeval ![-(w 0 ^ a), -(w 1 ^ a)] Q := by
    change aeval w (rename Fin.castSucc (signedPower a Q)) = _
    rw [aeval_rename]
    have hargs : w ∘ Fin.castSucc = ![w 0, w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs, aeval_signedPower]
  have htransfer (F : Type) [Field F] [CharZero F] [Algebra ℂ F] [IsCurve ℂ F]
      (w : Fin 3 → F) (j : Fin 3) (hj : Nonconstant ℂ (w j)) (hg : genus ℂ F ≤ 1)
      (he : w 0 ^ a + w 1 ^ a + w 2 ^ c = 1)
      (hx : w 0 ≠ 0) (hy : w 1 ≠ 0) (hz : w 2 ≠ 0) :
      aeval ![-(w 0 ^ a), -(w 1 ^ a)] Q = 0 := by
    by_contra hbad
    let E : MvPolynomial (Fin 3) ℚ := X 0 ^ a + X 1 ^ a + X 2 ^ c - 1
    let B : MvPolynomial (Fin 3) ℚ := X 0 * X 1 * X 2 * T
    have hE : aeval w E = 0 := by simp [E, he]
    have hB : aeval w B ≠ 0 := by simp [B, htest, hx, hy, hz, hbad]
    obtain ⟨L, _, _, _, _, v, hgen, hvj, heq, hne⟩ := specialize (k := ℂ) w j hj hg
      {E} {B} (by simpa) (by simpa)
    have he' : v 0 ^ a + v 1 ^ a + v 2 ^ c = 1 := by
      simpa [E, sub_eq_zero] using heq E (by simp)
    have hb' : v 0 * v 1 * v 2 * aeval ![-(v 0 ^ a), -(v 1 ^ a)] Q ≠ 0 := by
      simpa [B, htest] using hne B (by simp)
    obtain ⟨⟨⟨hx', hy'⟩, hz'⟩, hbad'⟩ :
        ((v 0 ≠ 0 ∧ v 1 ≠ 0) ∧ v 2 ≠ 0) ∧ aeval ![-(v 0 ^ a), -(v 1 ^ a)] Q ≠ 0 := by
      simpa only [mul_ne_zero_iff] using hb'
    exact hbad' (halg L (v 0) (v 1) (v 2) hx' hy' hz' he' (hgen.trans_le hg)
      (nonconstant_triple hvj))
  -- In the plane, the extra factors include every triple on the coordinate boundary.
  let P : MvPolynomial (Fin 2) ℂ :=
    X 0 * X 1 * (1 - X 0 ^ a - X 1 ^ a) * map (algebraMap ℚ ℂ) S
  have hS : S ≠ 0 := fun h => hQ (signedPower_injective ha₀ (h.trans (map_zero _).symm))
  have hSℂ : map (algebraMap ℚ ℂ) S ≠ 0 := fun h =>
    hS (map_injective _ (algebraMap ℚ ℂ).injective (h.trans (map_zero _).symm))
  have hboundary : (1 - X 0 ^ a - X 1 ^ a : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    intro h
    have hh := congrArg (aeval (R := ℂ) (fun _ : Fin 2 => (0 : ℂ))) h
    simp [zero_pow ha₀.ne'] at hh
  have hP : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    hboundary) hSℂ
  refine (finite_above ha₀ hc₀ P hP).subset ?_
  rintro I ⟨F, _, _, _, w, hg, hgen, he, rfl⟩
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨j, hj⟩ := exists_nonconstant_coordinate w hgen
  have he' : w 0 ^ a + w 1 ^ a + w 2 ^ c = 1 := by simpa [sub_eq_zero] using he
  have hw : (![w 0, w 1, w 2] : Fin 3 → F) = w := by
    funext i
    fin_cases i <;> rfl
  refine ⟨F, inferInstance, inferInstance, w 0, w 1, w 2, nonconstant_triple hj, he', ?_,
    by rw [hw]⟩
  simp only [P, map_mul, map_sub, map_one, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, aeval_rat_map]
  have hthird : 1 - w 0 ^ a - w 1 ^ a = w 2 ^ c := by
    rw [← he']
    abel
  rw [hthird]
  by_cases hx : w 0 = 0
  · simp [hx]
  by_cases hy : w 1 = 0
  · simp [hy]
  by_cases hz : w 2 = 0
  · simp [hz, zero_pow hc₀.ne']
  have hvalue := htransfer F w j hj hg he' hx hy hz
  dsimp only [S]
  rw [aeval_signedPower, hvalue, mul_zero]

end AbcDConjecture.Corvaja
