/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Sparse.Newton
public import AbcDConjecture.Sparse.WidthRational.Fermat
public import AbcDConjecture.Sparse.WidthRational.Points
public import AbcDConjecture.Sparse.WidthRational.Polynomials
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
import AbcDConjecture.Sparse.Dilation
import AbcDConjecture.Sparse.Simplex
import AbcDConjecture.Sparse.WeightedEstimate
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

/-! # Remark 3: the term-count bound and the width bound for a cubic triangle -/

namespace AbcDConjecture.Sparse

open MvPolynomial

/-- The strict integral threshold leaves a uniform half-unit margin in the exponent. -/
private theorem primitive_power_box (m P : ℕ) (hm : 3 ≤ m) (hP : 0 < P) :
    ∃ L : ℕ, ∀ c y : Fin m → ℤ, ∀ d : ℕ,
      m * (m - 1).choose 2 < d → (∀ i, c i ≠ 0) → (∀ i, y i ≠ 0) →
      (∏ i, (c i).natAbs) ≤ P → Finset.univ.gcd (fun i ↦ (y i).natAbs) = 1 →
      (∑ i, c i * y i ^ d) = 0 → NoVanishingSubsum Finset.univ (fun i ↦ c i * y i ^ d) →
      ∀ i, (y i).natAbs ≤ L := by
  let ε : ℝ := 1 / (2 * (m : ℝ))
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < 2 * (m : ℝ) := by linarith
  have hε : ε ∈ Set.Ioo 0 1 :=
    ⟨div_pos one_pos hden, (div_lt_iff₀ hden).2 (by linarith)⟩
  have hmε : (m : ℝ) * ε = 1 / 2 := by
    dsimp [ε]
    field_simp
  obtain ⟨K, -, hKbound⟩ := weighted_power_height_estimate m P hm hP ε hε
  obtain ⟨L, hL⟩ := exists_nat_ge (K ^ 2)
  refine ⟨L, ?_⟩
  intro c y d hd hc hy hprod hgcd hsum hsub i
  let M : ℝ := (Finset.univ.sup fun j ↦ (y j).natAbs : ℕ)
  let A : ℝ := (m : ℝ) * (((m - 1).choose 2 : ℕ) + ε)
  have hi : (y i).natAbs ≤ Finset.univ.sup (fun j ↦ (y j).natAbs) :=
    Finset.le_sup (f := fun j ↦ (y j).natAbs) (Finset.mem_univ i)
  have hM : 1 ≤ M := by
    have hyi := Int.natAbs_pos.mpr (hy i)
    have hsup : 1 ≤ Finset.univ.sup (fun j ↦ (y j).natAbs) := by omega
    dsimp [M]
    exact_mod_cast hsup
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hest : M ^ d ≤ K * M ^ A :=
    hKbound (Fin m) (Fintype.card_fin m) c y d (by omega) hc hy hprod hgcd hsum hsub
  have hnext : (m : ℝ) * (((m - 1).choose 2 : ℕ) : ℝ) + 1 ≤ (d : ℝ) := by
    exact_mod_cast (show m * (m - 1).choose 2 + 1 ≤ d from hd)
  have hmargin : 1 / 2 + A ≤ (d : ℝ) := by
    dsimp [A]
    rw [mul_add, hmε]
    linarith
  have hhalf : M ^ (1 / 2 : ℝ) ≤ K := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hMpos A)
    calc
      M ^ (1 / 2 : ℝ) * M ^ A = M ^ (1 / 2 + A) := (Real.rpow_add hMpos _ _).symm
      _ ≤ M ^ d := (Real.rpow_le_rpow_of_exponent_le hM hmargin).trans_eq (Real.rpow_natCast M d)
      _ ≤ K * M ^ A := hest
  have hsq : (M ^ (1 / 2 : ℝ)) ^ 2 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    norm_num
  have hML : M ≤ (L : ℝ) := calc
    M = (M ^ (1 / 2 : ℝ)) ^ 2 := hsq.symm
    _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.rpow_pos_of_pos hMpos _).le hhalf 2
    _ ≤ (L : ℝ) := hL
  have hiR : ((y i).natAbs : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast hi
  exact_mod_cast hiR.trans hML

/-- Remark 3. The Fermat line and the cubic illustrate the width threshold, which can
improve on the uniform bound for the primitive monomial coordinates themselves. -/
public theorem affine_cubic_width_comparison :
    (fermatLine.support.card = 3 ∧ newtonDim fermatLine = 2 ∧ cornerCount fermatLine = 3 ∧
      polyWidth fermatLine = 1 ∧ ∀ d : ℕ, 4 ≤ d → {p : ℚ × ℚ | p.1 ^ d + p.2 ^ d = 1}.Finite) ∧
    (let f : MvPolynomial (Fin 2) ℤ := X 0 ^ 3 + X 1 ^ 3 + X 0 * X 1 + 1
     f.support = {Finsupp.single 0 3, Finsupp.single 1 3,
       Finsupp.single 0 1 + Finsupp.single 1 1, 0} ∧ f.support.card = 4 ∧
       newtonDim f = 2 ∧ cornerCount f = 3 ∧ polyWidth f = 3 ∧ ∀ d : ℕ,
         (cornerCount f * (f.support.card - 1).choose 2 < d * polyWidth f ↔ 4 ≤ d) ∧
         (f.support.card * (f.support.card - 1).choose 2 < d ↔ 13 ≤ d) ∧
         (4 ≤ d → (rationalPowerPoints f d).Finite)) ∧
    ∀ m P : ℕ, 3 ≤ m → 0 < P → ∃ L : ℕ, ∀ c y : Fin m → ℤ, ∀ d : ℕ,
      m * (m - 1).choose 2 < d → (∀ i, c i ≠ 0) → (∀ i, y i ≠ 0) →
      (∏ i, (c i).natAbs) ≤ P → Finset.univ.gcd (fun i ↦ (y i).natAbs) = 1 →
      (∑ i, c i * y i ^ d) = 0 → NoVanishingSubsum Finset.univ (fun i ↦ c i * y i ^ d) →
      ∀ i, (y i).natAbs ≤ L := by
  refine ⟨finite_fermat_pairs, ?_, primitive_power_box⟩
  dsimp only
  let x : MvPolynomial (Fin 2) ℤ := X 0
  let y : MvPolynomial (Fin 2) ℤ := X 1
  let f := x ^ 3 + y ^ 3 + x * y + 1
  have hs : f.support = {Finsupp.single 0 3, Finsupp.single 1 3,
      Finsupp.single 0 1 + Finsupp.single 1 1, 0} := by
    have hxy : x * y = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      simp only [x, y, X, monomial_mul_monomial, mul_one]
    ext a
    simp only [mem_support_iff, f, hxy, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, x, y,
      coeff_X_pow, coeff_monomial, coeff_one, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all [eq_comm]
  have hcard : f.support.card = 4 := by
    rw [hs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat' apply And.intro
    all_goals
      intro h
      first
      | simpa [Finsupp.single_apply] using congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) h
      | simpa [Finsupp.single_apply] using congrArg (fun e : Fin 2 →₀ ℕ ↦ e 1) h
  have hpow (i : Fin 2) : Finsupp.single i 3 ∈ f.support := by
    rw [hs]
    rcases eq_or_ne i 0 with rfl | hi
    · exact Finset.mem_insert_self _ _
    · rw [Fin.eq_one_of_ne_zero _ hi]
      simp
  have hdeg : f.totalDegree = 3 := by
    apply le_antisymm
    · have hx3 : (x ^ 3).totalDegree = 3 := totalDegree_X_pow _ _
      have hy3 : (y ^ 3).totalDegree = 3 := totalDegree_X_pow _ _
      have hxy := totalDegree_mul x y
      have hx1 : x.totalDegree = 1 := totalDegree_X _
      have hy1 : y.totalDegree = 1 := totalDegree_X _
      refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (totalDegree_add _ _).trans (max_le ?_ (by omega))
      exact (totalDegree_add _ _).trans (by rw [hx3, hy3, max_self])
    · simpa using le_totalDegree (hpow 0)
  obtain ⟨-, hdim, hcorners, hwidth, -⟩ :=
    affine_pure_powers_width (by decide) (by decide) f hdeg (by rw [hs]; simp) hpow
  refine ⟨hs, hcard, hdim, hcorners, hwidth, fun d ↦ ?_⟩
  have hw : cornerCount f * (f.support.card - 1).choose 2 < d * polyWidth f ↔ 4 ≤ d := by
    rw [hcorners, hcard, hwidth]
    change 9 < d * 3 ↔ 4 ≤ d
    omega
  refine ⟨hw, ?_, fun hd ↦ ?_⟩
  · rw [hcard]
    change 12 < d ↔ 13 ≤ d
    omega
  · have hdpos : 0 < d := by omega
    exact ((affine_width_power_substitution.{0} d hdpos).2 f (by rw [hcard]; decide) hdim).1
      (hw.mpr hd)

end AbcDConjecture.Sparse
