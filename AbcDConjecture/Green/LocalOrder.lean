/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Cofactors
public import AbcDConjecture.Green.Field.Derivation
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.Perfect

/-!
# Local orders of normalized Wronskians

Each column of the normalized Wronskian contributes no pole at a unit and at most
`m - 1` at a zero. When the orders are multiples of `d`, every such zero contributes
at least `d` to the sum of orders.
-/

namespace AbcDConjecture.Green

open Function
open scoped BigOperators

/-- A lower bound for the local order of a determinant, obtained by adding the
lower bounds for the individual columns. -/
public theorem le_order_det_of_column_bounds {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (v : AddValuation R (WithTop ℤ)) (A : Matrix ι ι R) (L : ι → ℤ)
    (h : ∀ i j, (L j : WithTop ℤ) ≤ v (A i j)) :
    ((∑ j, L j : ℤ) : WithTop ℤ) ≤ v A.det := by
  classical
  rw [Matrix.det_apply']
  apply v.map_le_sum
  intro σ _
  have hsign (a : R) : v (((Equiv.Perm.sign σ : ℤ) : R) * a) = v a := by
    rcases Int.units_eq_one_or σ.sign with hσ | hσ <;> simp [hσ, v.map_neg]
  rw [hsign, WithTop.coe_sum]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, v.map_mul]
    exact add_le_add (h (σ j) j) ih

section Field

variable {K : Type*} [Field K]

/-- The determinant of the normalized columns `δ^[i] xⱼ / xⱼ`. The column
omitted from the original Wronskian is not part of `x`. -/
@[expose] public def normalizedLogDet (δ : K → K) {m : ℕ} (x : Fin m → K) : K :=
  (Matrix.of fun i j : Fin m => δ^[i.val] (x j) / x j).det

private theorem order_le_iterate_add (v : AddValuation K (WithTop ℤ)) {δ : K → K}
    (hloss : ∀ a, v a ≤ v (δ a) + 1) (a : K) (n : ℕ) :
    v a ≤ v (δ^[n] a) + (↑(n : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, WithTop.coe_add, WithTop.coe_one]
    refine ih.trans ((add_le_add_left (hloss (δ^[n] a)) ((n : ℤ) : WithTop ℤ)).trans_eq ?_)
    ac_rfl

/-- A regular unit has no logarithmic-derivative loss; otherwise the loss is at
most the number `n` of differentiations. -/
public theorem le_order_iterate_div (v : AddValuation K (WithTop ℤ)) {δ : K → K}
    (hregular : ∀ a, 0 ≤ v a → 0 ≤ v (δ a)) (hloss : ∀ a, v a ≤ v (δ a) + 1)
    {a : K} (ha : a ≠ 0) (hnonneg : 0 ≤ v a) (n : ℕ) :
    (↑(if v a = 0 then 0 else -(n : ℤ)) : WithTop ℤ) ≤ v (δ^[n] a / a) := by
  by_cases hu : v a = 0
  · have hiter (l : ℕ) : 0 ≤ v (δ^[l] a) := by
      induction l with
      | zero => exact hnonneg
      | succ l ih => rw [Function.iterate_succ_apply']; exact hregular _ ih
    simpa [hu, v.map_div] using hiter n
  · have hmul : v (δ^[n] a) = v (δ^[n] a / a) + v a := by
      rw [← v.map_mul, div_mul_cancel₀ _ ha]
    simp only [ite_eq_right hu]
    apply (add_le_add_iff_left_of_ne_top (v.ne_top_iff.mpr ha)).mp
    calc
      _ = v a + ((-(n : ℤ) : ℤ) : WithTop ℤ) := add_comm ..
      _ ≤ (v (δ^[n] a) + ((n : ℤ) : WithTop ℤ)) + ((-(n : ℤ) : ℤ) : WithTop ℤ) :=
        add_le_add_left (order_le_iterate_add v hloss a n) _
      _ = _ := by
        rw [add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, add_zero, hmul]

/-- The sum of column orders bounds the pole of the normalized determinant when
all the columns are regular and their orders are multiples of `d`. -/
public theorem normalizedLogDet_order_bound (v : AddValuation K (WithTop ℤ)) {δ : K → K}
    (hregular : ∀ a, 0 ≤ v a → 0 ≤ v (δ a)) (hloss : ∀ a, v a ≤ v (δ a) + 1)
    {m d : ℕ} {x : Fin m → K} (hx : ∀ j, x j ≠ 0) (hreg : ∀ j, 0 ≤ v (x j))
    (hd : ∀ j, (d : ℤ) ∣ (v (x j)).untop₀) (hC : normalizedLogDet δ x ≠ 0) :
    (d : ℤ) * -(v (normalizedLogDet δ x)).untop₀ ≤
      ((m : ℤ) - 1) * ∑ j, (v (x j)).untop₀ := by
  let L (j : Fin m) : ℤ := if v (x j) = 0 then 0 else -((m : ℤ) - 1)
  have hdet : (↑(∑ j, L j) : WithTop ℤ) ≤ v (normalizedLogDet δ x) := by
    apply le_order_det_of_column_bounds v _ L
    intro i j
    change (L j : WithTop ℤ) ≤ v (δ^[i.val] (x j) / x j)
    refine le_trans (WithTop.coe_le_coe.mpr ?_) (le_order_iterate_div v hregular hloss (hx j)
      (hreg j) i.val)
    have hi := i.isLt
    by_cases hj : v (x j) = 0
    · simp [L, hj]
    · simp only [L, ite_eq_right hj]
      omega
  have hdet' : (∑ j, L j) ≤ (v (normalizedLogDet δ x)).untop₀ := by
    rwa [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hC), WithTop.coe_le_coe] at hdet
  have hcol (j : Fin m) : (d : ℤ) * -L j ≤ ((m : ℤ) - 1) * (v (x j)).untop₀ := by
    by_cases hj : v (x j) = 0
    · simp [L, hj]
    · have hr : 0 < (v (x j)).untop₀ := by
        have hh := lt_of_le_of_ne (hreg j) (Ne.symm hj)
        rwa [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (hx j)),
          ← WithTop.coe_zero, WithTop.coe_lt_coe] at hh
      obtain ⟨q, hq⟩ := hd j
      have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg _
      have hq0 : 0 < q := by
        by_contra! hq0
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hd0 hq0)) (hq ▸ hr)
      have hle : (d : ℤ) ≤ (v (x j)).untop₀ := by
        rw [hq]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hd0
      have hm := j.isLt
      simpa only [L, ite_eq_right hj, neg_neg, mul_comm (d : ℤ)] using
        mul_le_mul_of_nonneg_left hle (show 0 ≤ (m : ℤ) - 1 by omega)
  calc
    _ ≤ (d : ℤ) * -(∑ j, L j) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hdet') (Int.natCast_nonneg _)
    _ = ∑ j, (d : ℤ) * -L j := by rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    _ ≤ ∑ j, ((m : ℤ) - 1) * (v (x j)).untop₀ := Finset.sum_le_sum fun j _ => hcol j
    _ = _ := (Finset.mul_sum ..).symm

/-- Normalize by a coordinate of minimum local order and omit that coordinate.
A constant factor of order zero does not affect the orders of `d`-th powers.
The estimate does not require the original columns to sum to zero; that relation
is used to compare different choices of omitted column, not to bound this one. -/
public theorem normalizedLogDet_ratios_order_bound (v : AddValuation K (WithTop ℤ)) {δ : K → K}
    (hregular : ∀ a, 0 ≤ v a → 0 ≤ v (δ a)) (hloss : ∀ a, v a ≤ v (δ a) + 1)
    {m d : ℕ} {y : Fin (m + 1) → K} (hy : ∀ j, y j ≠ 0)
    (hpower : ∀ j, ∃ c u : K, v c = 0 ∧ y j = c * u ^ d)
    (b : Fin (m + 1)) (hb : ∀ j, v (y b) ≤ v (y j))
    (hC : normalizedLogDet δ (fun j => y (b.succAbove j) / y b) ≠ 0) :
    (d : ℤ) * -(v (normalizedLogDet δ (fun j => y (b.succAbove j) / y b))).untop₀ ≤
      ((m : ℤ) - 1) * ∑ j, ((v (y j)).untop₀ - (v (y b)).untop₀) := by
  classical
  let r (j : Fin (m + 1)) := (v (y j)).untop₀
  have hcast (j) : (r j : WithTop ℤ) = v (y j) :=
    WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (hy j))
  have hratio (j) : v (y j / y b) = (↑(r j - r b) : WithTop ℤ) := by
    rw [v.map_div, WithTop.LinearOrderedAddCommGroup.coe_sub, hcast, hcast]
  have hdiv (j) : (d : ℤ) ∣ r j := by
    obtain ⟨c, u, hc, he⟩ := hpower j
    by_cases hd : d = 0
    · simp [r, he, hd, hc]
    · have hu : u ≠ 0 := by
        rintro rfl
        exact hy j (by simp [he, hd])
      have hu' := WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hu)
      refine ⟨(v u).untop₀, ?_⟩
      have he' : v (y j) = (↑(d • (v u).untop₀) : WithTop ℤ) := by
        rw [he, v.map_mul, hc, zero_add, v.map_pow, WithTop.coe_nsmul, hu']
      simp only [r, he', WithTop.untop₀_coe, nsmul_eq_mul]
  have hmin (j) : 0 ≤ r j - r b := by
    apply sub_nonneg.mpr
    exact WithTop.coe_le_coe.mp (by simpa only [hcast] using hb j)
  have h := normalizedLogDet_order_bound v hregular hloss
    (fun j => div_ne_zero (hy (b.succAbove j)) (hy b))
    (fun j => by rw [hratio, ← WithTop.coe_zero]; exact WithTop.coe_le_coe.mpr (hmin _))
    (fun j => by rw [hratio, WithTop.untop₀_coe]; exact dvd_sub (hdiv _) (hdiv b)) hC
  simp only [hratio, WithTop.untop₀_coe] at h
  rw [Fin.sum_univ_succAbove (fun j => r j - r b) b, sub_self, zero_add]
  exact h

/-- The local pole bound for the signed normalized Wronskian minor. The sign and the
common rescaling by the inverse of the omitted coordinate leave its order unchanged. -/
public theorem normMinor_order_bound_of_min {k : Type*} [Field k] [Algebra k K]
    (v : AddValuation K (WithTop ℤ)) (δ : Derivation k K K)
    (hregular : ∀ a, 0 ≤ v a → 0 ≤ v (δ a)) (hloss : ∀ a, v a ≤ v (δ a) + 1)
    {m d : ℕ} {y : Fin (m + 1) → K} (hy : ∀ j, y j ≠ 0)
    (hpower : ∀ j, ∃ c u : K, v c = 0 ∧ y j = c * u ^ d)
    (b : Fin (m + 1)) (hb : ∀ j, v (y b) ≤ v (y j))
    (hC : normMinor δ y b ≠ 0) :
    (d : ℤ) * -(v (normMinor δ y b)).untop₀ ≤
      ((m : ℤ) - 1) * ∑ j, ((v (y j)).untop₀ - (v (y b)).untop₀) := by
  let C := normalizedLogDet (δ : K → K) (fun j => y (b.succAbove j) / y b)
  have hs : normMinor δ y b = (-1 : K) ^ b.val * C := by
    calc
      _ = normMinor δ (fun j => y j / y b) b := by
        simpa only [div_eq_inv_mul] using (normMinor_scale δ y b (inv_ne_zero (hy b))).symm
      _ = _ := by rw [normMinor_eq_det]; simp only [C, normalizedLogDet, Module.End.pow_apply]; rfl
  rw [hs, v.map_mul, v.map_pow, v.map_neg, v.map_one, nsmul_zero, zero_add]
  exact normalizedLogDet_ratios_order_bound v hregular hloss hy hpower b hb
    (fun hz => hC (by simp [hs, show C = 0 from hz]))

end Field

section Meromorphic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- Meromorphic differentiation preserves regularity: use the analytic representative on
the punctured neighborhood. -/
public theorem meromorphic_deriv_order_nonneg {f : 𝕜 → 𝕜} {z : 𝕜}
    (hf : MeromorphicAt f z) (ho : 0 ≤ meromorphicOrderAt f z) :
    0 ≤ meromorphicOrderAt (deriv f) z := by
  obtain ⟨g, hg, he⟩ := hf.meromorphicOrderAt_nonneg_iff.mp ho
  rw [meromorphicOrderAt_congr he.nhdsNE_deriv]
  exact hg.deriv.meromorphicOrderAt_nonneg

/-- Meromorphic differentiation loses at most one in local order, including when
the germ vanishes identically. -/
public theorem meromorphic_order_le_deriv_add_one [CharZero 𝕜] {f : 𝕜 → 𝕜} {z : 𝕜}
    (hf : MeromorphicAt f z) : meromorphicOrderAt f z ≤ meromorphicOrderAt (deriv f) z + 1 := by
  by_cases ht : meromorphicOrderAt f z = ⊤
  · have he : f =ᶠ[nhdsWithin z {z}ᶜ] (0 : 𝕜 → 𝕜) :=
      meromorphicOrderAt_eq_top_iff.mp ht
    have he' : meromorphicOrderAt (deriv f) z = ⊤ := meromorphicOrderAt_eq_top_iff.mpr
      (he.nhdsNE_deriv.mono fun w hw => by simpa using hw)
    simp [he']
  · by_cases hz : meromorphicOrderAt f z = 0
    · rw [hz]
      exact le_trans (meromorphic_deriv_order_nonneg hf hz.ge) (le_add_of_nonneg_right zero_le_one)
    · let n := (meromorphicOrderAt f z).untop₀
      have hn : (n : WithTop ℤ) = meromorphicOrderAt f z := WithTop.coe_untop₀_of_ne_top ht
      have hn0 : n ≠ 0 := by rintro hn0; exact hz (by rw [← hn, hn0, WithTop.coe_zero])
      rw [meromorphicOrderAt_deriv_eq_sub_one (Int.cast_ne_zero.mpr hn0) hn.symm, ← hn,
        ← WithTop.coe_one, ← WithTop.coe_add, sub_add_cancel]

end Meromorphic

section Mero

open Set MeromorphicOn.GermRing

/-- The discrete additive valuation at a point of the global meromorphic field. -/
@[expose] public noncomputable def meroOrder (z : ℂ) : AddValuation Mero (WithTop ℤ) :=
  AddValuation.of (fun a : Mero => orderAt a z)
    (orderAt_zero PerfectSpace.univ_preperfect (mem_univ z))
    (orderAt_one PerfectSpace.univ_preperfect (mem_univ z))
    (min_orderAt_le_orderAt_add PerfectSpace.univ_preperfect (mem_univ z))
    (orderAt_mul PerfectSpace.univ_preperfect (mem_univ z))

/-- The valuation agrees with the order of the chosen meromorphic representative. -/
public theorem meroOrder_apply (z : ℂ) (a : Mero) :
    meroOrder z a = meromorphicOrderAt (out a) z := rfl

/-- A globally meromorphic function and its germ have the same order at each point. -/
public theorem meroOrder_toGerm (z : ℂ) {f : ℂ → ℂ} (hf : Meromorphic f) :
    meroOrder z (toGerm hf) = meromorphicOrderAt f z :=
  orderAt_coe PerfectSpace.univ_preperfect hf.meromorphicOn (mem_univ z) (coe_toGerm hf).symm

private theorem meroOrder_deriv (z : ℂ) (a : Mero) :
    meroOrder z (meroDeriv a) = meromorphicOrderAt (deriv (out a)) z := by
  change meroOrder z (toGerm (meromorphic_out a).deriv) = _
  exact meroOrder_toGerm z (meromorphic_out a).deriv

/-- The derivative of a regular meromorphic germ is regular. -/
public theorem meroOrder_deriv_nonneg (z : ℂ) (a : Mero) (ha : 0 ≤ meroOrder z a) :
    0 ≤ meroOrder z (meroDeriv a) := by
  rw [meroOrder_deriv]
  exact meromorphic_deriv_order_nonneg (meromorphic_out a z) ha

/-- Derivation lowers the order of a meromorphic germ by at most one. -/
public theorem meroOrder_le_deriv_add_one (z : ℂ) (a : Mero) :
    meroOrder z a ≤ meroOrder z (meroDeriv a) + 1 := by
  rw [meroOrder_apply, meroOrder_deriv]
  exact meromorphic_order_le_deriv_add_one (meromorphic_out a z)

/-- A nonzero constant germ is a unit at every point. -/
public theorem meroOrder_algebraMap (z : ℂ) {c : ℂ} (hc : c ≠ 0) :
    meroOrder z (algebraMap ℂ Mero c) = 0 := by
  classical
  change orderAt (algebraMap ℂ Mero c) z = 0
  rw [orderAt_eq_of_out_eventuallyEq PerfectSpace.univ_preperfect (mem_univ z)
    (fun w _ => MeromorphicAt.const c w) (out_algebraMap c), meromorphicOrderAt_const]
  simp [hc]

/-- The local pole estimate for the signed normalized meromorphic Wronskian minor. -/
public theorem mero_normMinor_order_bound (z : ℂ) {m d : ℕ} {y : Fin (m + 1) → Mero}
    (hy : ∀ j, y j ≠ 0)
    (hpower : ∀ j, ∃ (c : ℂ) (u : Mero), c ≠ 0 ∧ y j = algebraMap ℂ Mero c * u ^ d)
    (b : Fin (m + 1)) (hb : ∀ j, meroOrder z (y b) ≤ meroOrder z (y j))
    (hC : normMinor meroDeriv y b ≠ 0) :
    (d : ℤ) * -(meroOrder z (normMinor meroDeriv y b)).untop₀ ≤
      ((m : ℤ) - 1) * ∑ j, ((meroOrder z (y j)).untop₀ - (meroOrder z (y b)).untop₀) :=
  normMinor_order_bound_of_min (meroOrder z) meroDeriv (meroOrder_deriv_nonneg z)
    (meroOrder_le_deriv_add_one z) hy (fun j => by
      obtain ⟨c, u, hc, h⟩ := hpower j
      exact ⟨algebraMap ℂ Mero c, u, meroOrder_algebraMap z hc, h⟩) b hb hC

end Mero

end AbcDConjecture.Green
