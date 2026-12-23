/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.Plane.Projection
import AbcDConjecture.Remarks.Fermat.Curves.ProjectionDifferential
import AbcDConjecture.Remarks.Fermat.Curves.ProjectionField
public import AbcDConjecture.Remarks.Fermat.Curves.ProjectionPlane
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Degrees and the canonical slope in the plane projection cases -/

public section

namespace AbcDConjecture.Plane

open Vojta.Unbounded.Four
open scoped BigOperators IntermediateField Polynomial

variable {K F : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] [IsCurve K F]

attribute [local instance] FunctionField.divisorTheory

/-- A relation on the three retained powers in which each coefficient is nonzero. The
signed powers can be used instead, since multiplying a coefficient by a sign preserves
nonvanishing. -/
def ThreeTermRelation (n : ℕ) (x : Fin 4 → F) (l : Fin 4) : Prop :=
  ∃ b : Fin 4 → Kˣ, ∑ i ∈ Finset.univ.erase l, algebraMap K F (b i : K) * x i ^ n = 0

private theorem deg_lineDiv_div {x : Fin 4 → F} {b j : Fin 4} (hb : x b = 1) (hj : x j ≠ 0) :
    deg (lineDiv K (fun i ↦ x i / x j)) = deg (lineDiv K x) := by
  have h : lineDiv K (fun i ↦ x i / x j) = lineDiv K x + divs (x j) := by
    ext P
    rw [Finsupp.add_apply, divs_apply]
    apply le_antisymm
    · obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv (fun i ↦ x i / x j) P
      rw [← hi]
      by_cases hz : x i = 0
      · simpa only [hz, zero_div, P.ord_zero, neg_zero] using
          neg_le_iff_add_nonneg.mp (neg_ord_le_lineDiv x P j)
      rw [P.ord_div hz hj, neg_sub]
      linarith only [neg_ord_le_lineDiv x P i]
    · obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv x P
      by_cases hz : x i = 0
      · have h₁ := neg_ord_le_lineDiv (fun i ↦ x i / x j) P b
        rw [hb, P.ord_div one_ne_zero hj, P.ord_one, zero_sub, neg_neg] at h₁
        simpa only [← hi, hz, P.ord_zero, neg_zero, zero_add] using h₁
      · have h₁ := neg_ord_le_lineDiv (fun i ↦ x i / x j) P i
        rw [P.ord_div hz hj, neg_sub] at h₁
        linarith only [h₁, hi]
  rw [h, map_add, deg_divs, add_zero]

private theorem diagonal_relation_poles {n : ℕ} (hn : 0 < n) {A B : K} (hA : A ≠ 0)
    (hB : B ≠ 0) {t y : F} (ht : Nonconstant K t)
    (he : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A) :
    poles (k := K) y = poles (k := K) t := by
  ext P
  obtain ⟨hp, hr, _⟩ := diagonalChart_orders hn hA hB ht he P
  by_cases h : P.ord t < 0
  · rw [poles_apply, poles_apply, hp h]
  · rw [poles_apply_eq_zero.mpr (le_of_not_gt h), poles_apply_eq_zero.mpr (hr (le_of_not_gt h))]

/-- Projection away from coordinate `l` in the zero-coordinate and three-term cases.
The retained ratios `t` and `y` generate the plane image field `K⟮t⟯⟮y⟯` (inside `F`).
The two degrees in the tower are the plane degree `n` and the actual degree of the
projection, whose product is the source hyperplane degree `h`. The canonical degree
is at least `(n - 3) * h`. -/
theorem diagonal_plane_projection {n : ℕ} (hn : 3 ≤ n) (a : Fin 4 → Kˣ) (x : Fin 4 → F)
    {b : Fin 4} (hb : x b = 1)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0)
    (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j)) (l : Fin 4)
    (hplane : x l = 0 ∨ ThreeTermRelation (K := K) n x l) :
    ∃ (i r j : Fin 4) (A B : K),
      (i ≠ r ∧ i ≠ j ∧ r ≠ j ∧ i ≠ l ∧ r ≠ l ∧ j ≠ l) ∧ x j ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      let t := x i / x j
      let y := x r / x j
      Nonconstant K t ∧ y ^ n = algebraMap K F B * t ^ n + algebraMap K F A ∧
      Module.finrank K⟮t⟯ K⟮t⟯⟮y⟯ = n ∧
      (n : ℤ) * (Module.finrank K⟮t⟯⟮y⟯ F : ℤ) = deg (lineDiv K x) ∧
      0 < deg (lineDiv K x) ∧
      ((n : ℤ) - 3) * deg (lineDiv K x) ≤ 2 * (genus K F : ℤ) - 2 := by
  classical
  have hn₀ : 0 < n := by omega
  obtain ⟨i, j, hi, hj, hj₀, ht⟩ := projection_nonconstant hn₀ a x hs hnc l
  have hij : i ≠ j := by
    intro e
    apply ht
    exact ⟨1, by simp [e, hj₀]⟩
  obtain ⟨r, hri, hrj, hrl⟩ : ∃ r : Fin 4, r ≠ i ∧ r ≠ j ∧ r ≠ l := by
    by_contra! h
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {i, j, l} := by
      intro v _
      by_cases hvi : v = i
      · simp [hvi]
      by_cases hvj : v = j
      · simp [hvj]
      simp [h v hvi hvj]
    have hle := Finset.card_le_card hsub
    simp [Finset.card_insert_of_notMem, hi, hj, hij] at hle
  have hset : Finset.univ.erase l = ({i, r, j} : Finset (Fin 4)) := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases (by simpa using hz : z = i ∨ z = r ∨ z = j) with rfl | rfl | rfl
      · simp [hi]
      · simp [hrl]
      · simp [hj]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ l)]
      simp [Finset.card_insert_of_notMem, hri.symm, hij, hrj]
  obtain ⟨c, hc⟩ : ThreeTermRelation (K := K) n x l := by
    refine hplane.elim (fun hz ↦ ⟨a, ?_⟩) id
    have h := Finset.sum_erase_add Finset.univ (fun i ↦ algebraMap K F (a i : K) * x i ^ n)
      (Finset.mem_univ l)
    simpa only [hz, zero_pow hn₀.ne', mul_zero, add_zero, hs] using h
  let t := x i / x j
  let y := x r / x j
  let A : K := -(c j : K) / (c r : K)
  let B : K := -(c i : K) / (c r : K)
  have hA : A ≠ 0 := div_ne_zero (neg_ne_zero.mpr (c j).ne_zero) (c r).ne_zero
  have hB : B ≠ 0 := div_ne_zero (neg_ne_zero.mpr (c i).ne_zero) (c r).ne_zero
  have hc' : ∑ u ∈ Finset.univ.erase l, algebraMap K F (c u : K) * (x u / x j) ^ n = 0 := by
    simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hc, zero_div]
  rw [hset, Finset.sum_insert (by simp [hri.symm, hij]), Finset.sum_insert (by simp [hrj]),
    Finset.sum_singleton, div_self hj₀, one_pow, mul_one] at hc'
  have he : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A := by
    have hcr : algebraMap K F (c r : K) ≠ 0 := (map_ne_zero (algebraMap K F)).mpr (c r).ne_zero
    dsimp only [A, B]
    rw [map_div₀, map_div₀, map_neg, map_neg]
    field_simp
    change algebraMap K F (c i : K) * t ^ n +
      (algebraMap K F (c r : K) * y ^ n + algebraMap K F (c j : K)) = 0 at hc'
    linear_combination hc'
  let z : Fin 4 → F := fun m ↦ x m / x j
  have hheight : lineDiv K z = poles (k := K) t := by
    have hlin (m : Fin 4) : -divs (k := K) (z m) ≤ lineDiv K z := neg_divs_le_lineDiv z m
    have hzj : z j = 1 := div_self hj₀
    have hpos : 0 ≤ lineDiv K z := by simpa only [hzj, divs_one, neg_zero] using hlin j
    have hpole : poles (k := K) y = poles (k := K) t := diagonal_relation_poles hn₀ hA hB ht he
    have hnorm : ∑ m, algebraMap K F (a m : K) * z m ^ n = 0 := by
      simp only [z, div_pow, ← mul_div_assoc, ← Finset.sum_div, hs, zero_div]
    let v : Fin 4 → F := fun m ↦ algebraMap K F (a m : K) * z m ^ n
    have hlast : v l = -(∑ m ∈ Finset.univ.erase l, v m) :=
      add_eq_zero_iff_eq_neg'.mp ((Finset.sum_erase_add _ _ (Finset.mem_univ l)).trans hnorm)
    apply le_antisymm ?_ ((poles_le_iff hpos).mpr (hlin i))
    apply lineDiv_le_iff.mpr
    intro m P
    rw [Finsupp.neg_apply, divs_apply]
    change -P.ord (z m) ≤ poles (k := K) t P
    have hnonneg : 0 ≤ poles (k := K) t P := poles_nonneg t P
    have hret (m : Fin 4) (hm : m ∈ Finset.univ.erase l) :
        -P.ord (z m) ≤ poles (k := K) t P := by
      rw [hset] at hm
      rcases (by simpa using hm : m = i ∨ m = r ∨ m = j) with h | h | h
      · rw [h, poles_apply]; exact le_max_left ..
      · rw [h, ← hpole, poles_apply]; exact le_max_left ..
      · simpa only [h, hzj, P.ord_one, neg_zero] using hnonneg
    by_cases hml : m = l
    · subst m
      have hv (m : Fin 4) : P.ord (v m) = (n : ℤ) * P.ord (z m) := by
        rw [show v m = algebraMap K F (a m : K) * z m ^ n from rfl,
          P.ord_C_mul (a m).ne_zero, P.ord_pow]
      -- Scale all terms by a function of the opposite bound, then use regularity of sums.
      obtain ⟨q, hq, hqord⟩ := P.exists_ord_eq ((n : ℤ) * poles (k := K) t P)
      have hreg : P.Reg (q * v l) := by
        rw [hlast, mul_neg, P.reg_neg, Finset.mul_sum]
        apply P.reg_sum
        intro m hm
        by_cases hv₀ : v m = 0
        · simp [hv₀]
        change 0 ≤ P.ord (q * v m)
        rw [P.ord_mul hq hv₀, hqord, hv, ← mul_add]
        exact mul_nonneg (Int.natCast_nonneg _) (by have := hret m hm; omega)
      by_cases hv₀ : v l = 0
      · have hz : z l = 0 := (pow_eq_zero_iff hn₀.ne').mp
          ((mul_eq_zero.mp hv₀).resolve_left ((map_ne_zero (algebraMap K F)).mpr (a l).ne_zero))
        simpa only [hz, P.ord_zero, neg_zero] using hnonneg
      change _ ≤ _
      change 0 ≤ P.ord (q * v l) at hreg
      rw [P.ord_mul hq hv₀, hqord, hv, ← mul_add] at hreg
      have h := nonneg_of_mul_nonneg_right hreg (Int.natCast_pos.mpr hn₀)
      omega
    · exact hret m (Finset.mem_erase.mpr ⟨hml, Finset.mem_univ _⟩)
  have hdeg : deg (lineDiv K x) = fdeg (k := K) t := by
    rw [← deg_lineDiv_div (K := K) hb hj₀, show _ = deg (lineDiv K z) from rfl, hheight, deg_poles]
  have hnL := diagonalChart_finrank hn₀ hA hB ht he
  have htower := Module.finrank_mul_finrank K⟮t⟯ K⟮t⟯⟮y⟯ F
  rw [hnL, ← ht.fdeg_eq] at htower
  refine ⟨i, r, j, A, B, ⟨hri.symm, hij, hrj, hi, hrl, hj⟩, hj₀, hA, hB, ht, he, hnL, ?_, ?_, ?_⟩
  · rw [hdeg]
    exact_mod_cast htower
  · rw [hdeg]
    exact_mod_cast ht.fdeg_pos
  · rw [hdeg]
    exact diagonalChart_genus hn hA hB ht he

/-- In the two plane cases the projection has a smooth, irreducible plane image of
exact degree `n`. Its function field is the fraction field of the chart `Z = 1`,
and its pullback into `F` takes the two chart coordinates to the corresponding
ratios. With that algebra structure the degree is `h / n`, and the canonical slope
is at least `n - 3`. -/
theorem diagonal_plane_projection_model {n : ℕ} (hn : 3 ≤ n) (a : Fin 4 → Kˣ)
    (x : Fin 4 → F) {b : Fin 4} (hb : x b = 1)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0)
    (hnc : ∃ i j, x j ≠ 0 ∧ Nonconstant K (x i / x j)) (l : Fin 4)
    (hplane : x l = 0 ∨ ThreeTermRelation (K := K) n x l) :
    ∃ (i r j : Fin 4) (A B : K),
      (i ≠ r ∧ i ≠ j ∧ r ≠ j ∧ i ≠ l ∧ r ≠ l ∧ j ≠ l) ∧ x j ≠ 0 ∧
      let t := x i / x j
      let y := x r / x j
      let p := diagonalPlaneEquation n A B
      let q := diagonalChartEquation n A B
      let Q := AdjoinRoot q
      let L := K⟮t, y⟯
      p.IsHomogeneous n ∧ p.totalDegree = n ∧ Irreducible p ∧
      (∀ (E : Type*) [Field E] [Algebra K E] (w : Fin 3 → E), w ≠ 0 →
        ∃ m, MvPolynomial.aeval w (MvPolynomial.pderiv m p) ≠ 0) ∧
      MvPolynomial.aeval ![y, t, 1] p = 0 ∧
      ∃ e : FractionRing Q ≃ₐ[K] L,
        (e (algebraMap Q (FractionRing Q) (AdjoinRoot.of q Polynomial.X)) : F) = t ∧
        (e (algebraMap Q (FractionRing Q) (AdjoinRoot.root q)) : F) = y ∧
        let φ := L.val.comp e.toAlgHom
        letI := φ.toRingHom.toAlgebra
        (Module.finrank (FractionRing Q) F : ℚ) = (deg (lineDiv K x) : ℚ) / n ∧
        (n : ℚ) - 3 ≤ (2 * (genus K F : ℚ) - 2) / (deg (lineDiv K x) : ℚ) := by
  obtain ⟨i, r, j, A, B, hind, hj, hA, hB, ht, he, _, hdegree, hpos, hslope⟩ :=
    diagonal_plane_projection hn a x hb hs hnc l hplane
  let t := x i / x j
  let y := x r / x j
  let L := K⟮t, y⟯
  let q := diagonalChartEquation n A B
  let Q := AdjoinRoot q
  have hn₀ : 0 < n := by omega
  obtain ⟨e, et, ey⟩ := diagonalChart_fractionField hn₀ hA hB ht he
  refine ⟨i, r, j, A, B, hind, hj, diagonalPlaneEquation_homogeneous n A B,
    diagonalPlaneEquation_degree hn₀ A B, diagonalPlaneEquation_irreducible hn₀ hA hB,
    fun E _ _ w hw ↦ diagonalPlaneEquation_jacobian hn₀ hA hB w hw,
    diagonalPlaneEquation_aeval he, e, et, ey, ?_, ?_⟩
  · have hL : K⟮t⟯⟮y⟯.restrictScalars K = L :=
      IntermediateField.adjoin_simple_adjoin_simple K t y
    have hf : Module.finrank K⟮t⟯⟮y⟯ F = Module.finrank L F := by
      rw [← hL]
      rfl
    let : (Ideal.span {q}).IsPrime := Ideal.isPrime_span_singleton_of_prime
      (diagonalChartEquation_irreducible hn₀ hA hB).prime
    let : IsDomain Q := inferInstanceAs (IsDomain (K[X][X] ⧸ Ideal.span {q}))
    let φ := L.val.comp e.toAlgHom
    let := φ.toRingHom.toAlgebra
    have hdim : Module.finrank (FractionRing Q) F = Module.finrank L F :=
      Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
    change (Module.finrank (FractionRing Q) F : ℚ) = (deg (lineDiv K x) : ℚ) / n
    rw [hdim, ← hf, eq_div_iff (Nat.cast_ne_zero.mpr hn₀.ne'), mul_comm]
    exact_mod_cast hdegree
  · apply (le_div_iff₀ (Int.cast_pos.mpr hpos)).mpr
    exact_mod_cast hslope

end AbcDConjecture.Plane
