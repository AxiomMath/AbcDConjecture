/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton
public import AbcDConjecture.Sparse.WidthRational.Points
public import Mathlib.Data.Fin.VecNotation
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Sparse.Partial
import AbcDConjecture.Sparse.ProjectiveMonomials
import AbcDConjecture.Sparse.UnitRecovery
import AbcDConjecture.Sparse.WeightedEstimate
import AbcDConjecture.Sparse.ShortSubsum
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

/-! # Remark 3: a uniform exponent cutoff for non-unit rational points -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- Evaluating a partial form at coordinatewise powers amounts to powering each monomial value. -/
private theorem eval₂_partialForm_power {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (r : Fin n → ℚ) (d : ℕ) (I : Finset (Fin n →₀ ℕ)) :
    eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) (partialForm f I) =
      ∑ e ∈ I, (f.coeff e : ℚ) * (∏ i, r i ^ e i) ^ d := by
  rw [partialForm, eval₂_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← Finset.prod_pow]
  simp only [pow_right_comm]
  rfl

/-- Remark 3. The cutoff depends only on the number and absolute product bound of the
coefficients, not on the dimension, support, or solution. -/
public theorem affine_power_points_large_exponent_units :
    (∀ m P : ℕ, 3 ≤ m → 0 < P → ∃ B : ℕ, ∀ {n : ℕ} (f : MvPolynomial (Fin n) ℤ),
      f.support.card = m → newtonDim f = n → (∏ e ∈ f.support, (f.coeff e).natAbs) ≤ P →
      ∀ d : ℕ, B < d → ∀ r ∈ rationalPowerPoints f d, ∀ i, r i = 1 ∨ r i = -1) ∧
    (∀ d : ℕ, Odd d → ![(-1 : ℚ), -1] ∈ rationalPowerPoints
      (X 0 + X 1 + 2 : MvPolynomial (Fin 2) ℤ) d) := by
  classical
  constructor
  · intro m P hm hP
    obtain ⟨K, _, hK⟩ := weighted_power_height_estimate m P hm hP (1 / 2)
      (by norm_num [Set.mem_Ioo])
    -- The cutoff is fixed before choosing a dimension or a polynomial.
    let a : ℝ := (m : ℝ) * (((m - 1).choose 2 : ℕ) + 1 / 2)
    obtain ⟨A, hA⟩ := exists_nat_gt a
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
    refine ⟨A + N, ?_⟩
    intro n f hcard hdim hprod d hd r hr
    obtain ⟨hzero, hpartial⟩ := hr
    let u (e : f.support) : ℚ := ∏ i, r i ^ (e : Fin n →₀ ℕ) i
    have hu (e : f.support) : u e ≠ 0 := by
      have hproper : {(e : Fin n →₀ ℕ)} ⊂ f.support := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr e.property, ?_⟩
        intro heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_singleton] at hc
        omega
      have h := hpartial {(e : Fin n →₀ ℕ)} (Finset.singleton_nonempty _) hproper
      rw [eval₂_partialForm_power, Finset.sum_singleton] at h
      intro he
      exact h (by rw [show (∏ i, r i ^ (e : Fin n →₀ ℕ) i) = u e from rfl, he,
        zero_pow (by omega : d ≠ 0), mul_zero])
    have hs : f.support.Nonempty := Finset.card_pos.mp (by omega)
    let _ : Nonempty f.support := ⟨⟨hs.choose, hs.choose_spec⟩⟩
    obtain ⟨y, q, hq, hy, hg, hrep⟩ := exists_primitive_representative u hu
    let c (e : f.support) : ℤ := f.coeff e
    have hc (e : f.support) : c e ≠ 0 := mem_support_iff.mp e.property
    have hcp : (∏ e, (c e).natAbs) ≤ P := by
      rw [Finset.prod_coe_sort_eq_attach]
      exact (Finset.prod_attach f.support (fun e ↦ (f.coeff e).natAbs)).trans_le hprod
    let emb : f.support ↪ (Fin n →₀ ℕ) := Function.Embedding.subtype _
    have hfull : (Finset.univ : Finset f.support).map emb = f.support := by
      exact Finset.attach_map_val
    have hsum (I : Finset f.support) :
        eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) (partialForm f (I.map emb)) =
          q ^ d * ((∑ e ∈ I, c e * y e ^ d : ℤ) : ℚ) := by
      rw [eval₂_partialForm_power, Finset.sum_map, Int.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      change (c e : ℚ) * u e ^ d = q ^ d * ((c e * y e ^ d : ℤ) : ℚ)
      rw [hrep, mul_pow, Int.cast_mul, Int.cast_pow]
      ac_rfl
    have hysum : (∑ e, c e * y e ^ d) = 0 := by
      have h := hsum Finset.univ
      rw [hfull, partialForm, support_sum_monomial_coeff, hzero] at h
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hq))
    have hsub : NoVanishingSubsum Finset.univ (fun e ↦ c e * y e ^ d) := by
      intro I hI hproper hz
      have hmap : I.map emb ⊂ f.support := by
        have hmapped : I.map emb ⊂ Finset.univ.map emb := Finset.map_ssubset_map.mpr hproper
        simpa only [hfull] using hmapped
      apply hpartial (I.map emb) hI.map hmap
      rw [hsum, hz, Int.cast_zero, mul_zero]
    let M : ℕ := Finset.univ.sup fun e ↦ (y e).natAbs
    have hheight : (M : ℝ) ^ d ≤ K * (M : ℝ) ^ a :=
      hK f.support (by simpa only [Fintype.card_coe] using hcard) c y d (by omega)
        hc hy hcp hg hysum hsub
    have hM : M ≤ 1 := by
      by_contra! hM
      have h₂ : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
      have hpos : (0 : ℝ) < M := by linarith
      have hd' : (A : ℝ) + N < d := by exact_mod_cast hd
      have hNa : (N : ℝ) ≤ (d : ℝ) - a := by linarith
      have hdiff : (M : ℝ) ^ ((d : ℝ) - a) ≤ K := by
        rw [Real.rpow_sub hpos, Real.rpow_natCast, div_le_iff₀ (Real.rpow_pos_of_pos hpos a)]
        exact hheight
      exact (not_lt_of_ge hdiff) (calc
        K < (2 : ℝ) ^ N := hN
        _ ≤ (M : ℝ) ^ ((d : ℝ) - a) := by
          rw [← Real.rpow_natCast]
          exact (Real.rpow_le_rpow (by norm_num) h₂ (Nat.cast_nonneg N)).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hNa))
    apply signs_of_constant_monomial_abs f hdim r q hq
    intro e he
    let j : f.support := ⟨e, he⟩
    have hle : (y j).natAbs ≤ M :=
      Finset.le_sup (f := fun e ↦ (y e).natAbs) (Finset.mem_univ j)
    have hpos : 0 < (y j).natAbs := Int.natAbs_pos.mpr (hy j)
    have habs : |(y j : ℚ)| = 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (show (y j).natAbs = 1 by omega)
    change |u j| = |q|
    rw [hrep j, abs_mul, habs, mul_one]
  · intro d hd
    let f : MvPolynomial (Fin 2) ℤ := X 0 + X 1 + 2
    let r : Fin 2 → ℚ := ![-1, -1]
    have hr (i : Fin 2) : r i = -1 := by
      fin_cases i <;> rfl
    have hpow : (fun i ↦ r i ^ d) = fun _ ↦ (-1 : ℚ) :=
      funext fun i ↦ (congrArg (· ^ d) (hr i)).trans hd.neg_one_pow
    have hzero : eval₂ (Int.castRingHom ℚ) (fun i ↦ r i ^ d) f = 0 := by
      rw [hpow]
      norm_num [f, eval₂_add, eval₂_X]
    have hcard : f.support.card ≤ 3 := by
      have hC : (2 : MvPolynomial (Fin 2) ℤ) = C (2 : ℤ) := (C_eq_coe_nat 2).symm
      have hs := (support_add (p := (X 0 + X 1 : MvPolynomial (Fin 2) ℤ)) (q := 2)).trans
        (Finset.union_subset_union (support_add (p := X 0) (q := X 1)) (fun _ h ↦ h))
      rw [hC, support_X, support_X, support_C, ite_eq_right (by decide : (2 : ℤ) ≠ 0)] at hs
      refine (Finset.card_le_card hs).trans ?_
      rw [Finset.singleton_union, Finset.insert_union, Finset.singleton_union]
      exact Finset.card_le_three
    let t (e : Fin 2 →₀ ℕ) : ℚ := (f.coeff e : ℚ) * (∏ i, r i ^ e i) ^ d
    have hterms (e : Fin 2 →₀ ℕ) (he : e ∈ f.support) : t e ≠ 0 := by
      exact mul_ne_zero (Int.cast_ne_zero.mpr (mem_support_iff.mp he))
        (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [hr]))
    have htotal := eval₂_partialForm_power f r d f.support
    rw [partialForm, support_sum_monomial_coeff, hzero] at htotal
    refine ⟨hzero, ?_⟩
    intro I hI hproper
    rw [eval₂_partialForm_power]
    exact subsum_ne_zero_of_card_le_three hcard htotal.symm hterms hI hproper

end AbcDConjecture.Sparse
