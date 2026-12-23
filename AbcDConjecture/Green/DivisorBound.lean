/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Cofactors
public import AbcDConjecture.Green.Field.Derivation
public import AbcDConjecture.Green.Height
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.Topology.LocallyFinsupp
import AbcDConjecture.Green.LocalOrder
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Valuation.Basic

/-! # Divisor inequality for normalized meromorphic minors

At a point, divide the tuple by a coordinate of least order. The resulting orders
are nonnegative, and the cofactor identity expresses the order of the normalized
minor in terms of the original pole envelope and the last minor's divisor.
-/

namespace AbcDConjecture.Green

open Function MeromorphicOn.GermRing Set
open scoped BigOperators

private theorem poleEnvelope_apply_of_min {q : ℕ} (Y : Fin q → ℂ → ℂ) (z : ℂ)
    (b : Fin q) (hb : ∀ j, MeromorphicOn.divisor (Y b) univ z ≤
      MeromorphicOn.divisor (Y j) univ z) (hb₀ : MeromorphicOn.divisor (Y b) univ z ≤ 0) :
    poleEnvelope Y z = -MeromorphicOn.divisor (Y b) univ z := by
  rw [poleEnvelope_apply]
  apply le_antisymm
  · refine (Finset.fold_max_le _).mpr ⟨neg_nonneg.mpr hb₀, fun j _ ↦ ?_⟩
    rw [negPart_def]
    exact sup_le (neg_le_neg (hb j)) (neg_nonneg.mpr hb₀)
  · exact (Finset.le_fold_max _).mpr
      (Or.inr ⟨b, Finset.mem_univ b, neg_le_negPart _⟩)

/-- For a normalized zero-sum family of scalar multiples of `d`-th powers, the pole
 envelope minus the divisor of the last minor, scaled by `d`, is at most `m - 1` times
 the sum of the cleared coordinate divisors. -/
public theorem normMinor_divisor_bound {m d : ℕ} (y : Fin (m + 1) → Mero)
    (hy : ∀ i, y i ≠ 0)
    (hpower : ∀ i, ∃ (c : ℂ) (u : Mero), c ≠ 0 ∧ y i = algebraMap ℂ Mero c * u ^ d)
    (hsum : ∑ i, y i = 0) (hlast : y (Fin.last m) = 1)
    (hD : normMinor meroDeriv y (Fin.last m) ≠ 0) :
    let Y := fun i ↦ out (y i)
    let D := normMinor meroDeriv y (Fin.last m)
    d • (poleEnvelope Y - MeromorphicOn.divisor (out D) univ) ≤
      (m - 1) • ∑ j, (MeromorphicOn.divisor (Y j) univ + poleEnvelope Y) := by
  intro Y D
  have hm : 1 ≤ m := by
    by_contra! h
    have hm₀ : m = 0 := by omega
    subst m
    exact hy 0 (by simpa using hsum)
  apply locallyFinsuppWithin.le_def.mpr
  intro z
  let v := meroOrder z
  have hdiv (a : Mero) : MeromorphicOn.divisor (out a) univ z = (v a).untop₀ := by
    rw [MeromorphicOn.divisor_apply (meromorphicOn_out a) (mem_univ z), meroOrder_apply]
  let a (j : Fin (m + 1)) := MeromorphicOn.divisor (Y j) univ z
  obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  have hbmin (j : Fin (m + 1)) : a b ≤ a j := hb j (Finset.mem_univ j)
  have hlast₀ : a (Fin.last m) = 0 := by
    change MeromorphicOn.divisor (out (y (Fin.last m))) univ z = 0
    rw [hdiv, hlast, v.map_one, WithTop.untop₀_zero]
  have hP : poleEnvelope Y z = -a b :=
    poleEnvelope_apply_of_min Y z b hbmin (hlast₀ ▸ hbmin (Fin.last m))
  have ha (j : Fin (m + 1)) : (a j : WithTop ℤ) = v (y j) := by
    change (↑(MeromorphicOn.divisor (out (y j)) univ z) : WithTop ℤ) = _
    rw [hdiv, WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (hy j))]
  have hmin (j : Fin (m + 1)) : v (y b) ≤ v (y j) := by
    rw [← ha b, ← ha j, WithTop.coe_le_coe]
    exact hbmin j
  have hcofactor : normMinor meroDeriv y b = D * y b := by
    apply (div_eq_iff (hy b)).mp
    simpa only [D, hlast, div_one] using normMinor_div_eq meroDeriv hsum b (Fin.last m)
  have hC : normMinor meroDeriv y b ≠ 0 := hcofactor ▸ mul_ne_zero hD (hy b)
  have hminor := mero_normMinor_order_bound z hy hpower b hmin hC
  change (d : ℤ) * -(v (normMinor meroDeriv y b)).untop₀ ≤
    ((m : ℤ) - 1) * ∑ j, ((v (y j)).untop₀ - (v (y b)).untop₀) at hminor
  rw [hcofactor, v.map_mul, WithTop.untop₀_add (v.ne_top_iff.mpr hD) (v.ne_top_iff.mpr (hy b)),
    neg_add_rev, ← sub_eq_add_neg] at hminor
  simp only [locallyFinsuppWithin.coe_nsmul, locallyFinsuppWithin.coe_sub,
    locallyFinsuppWithin.coe_sum, locallyFinsuppWithin.coe_add, Pi.sub_apply, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one, hP]
  simpa only [a, Y, hdiv, sub_eq_add_neg] using hminor

end AbcDConjecture.Green
