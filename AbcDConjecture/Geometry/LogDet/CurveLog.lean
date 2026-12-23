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
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.LogDet.CanonicalDegree
import AbcDConjecture.Geometry.LogDet.CurveMinor
import AbcDConjecture.Geometry.LogDet.ProjectiveOrders
import AbcDConjecture.Geometry.LogDet.Relative
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Geometry.LogDet.Weight
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Finiteness.Basic

/-! # The rank-dependent marked-place estimate for a projective zero sum -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

/-- Below rank two all coordinates have the same principal divisor, so the line divisor
is its negative and has degree zero. -/
private theorem deg_lineDiv_eq_zero_of_finrank_lt_two {k F ι : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] [Finite ι] [Nonempty ι]
    (x : ι → F) (hx : ∀ i, x i ≠ 0) (hq : Module.finrank k (Submodule.span k (Set.range x)) < 2) :
    deg (lineDiv k x) = 0 := by
  classical
  let : DivisorTheory k := FunctionField.divisorTheory
  let V := Submodule.span k (Set.range x)
  let : Module.Finite k V := Module.Finite.span_of_finite k (Set.finite_range x)
  have hmem (i) : x i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hpos : 1 ≤ Module.finrank k V := Submodule.one_le_finrank_iff.mpr fun he ↦
    hx j (by simpa only [he, Submodule.mem_bot] using hmem j)
  change Module.finrank k V < 2 at hq
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one (by omega : Module.finrank k V = 1)
    (hmem j) (hx j)
  have heq (i) : divs (k := k) (x i) = divs (x j) := by
    have hi := hmem i
    rw [hspan] at hi
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hi
    have hne : a ≠ 0 := by
      rintro rfl
      exact hx i (ha.symm.trans (zero_smul k _))
    ext P
    rw [divs_apply, divs_apply, ← ha, P.ord_smul hne]
  simp only [lineDiv, heq, Finset.sup'_const, map_neg, deg_divs, neg_zero]

/-- At a marked place `u • Dᵤ` preserves the order bound of any regular input; at an
unmarked place the order bound needed is zero, and `Dᵤ` preserves regularity. -/
private theorem ord_le_log_iterate {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {u : F} (hu : P.ord u = 1) (Du : Derivation k F F)
    (hreg : ∀ f, P.Reg f → P.Reg (Du f))
    (hexact : ∀ f, P.ord f ≠ 0 → Du f ≠ 0 ∧ P.ord (Du f) = P.ord f - 1)
    {e : ℕ} {z : F} (hz : P.Reg z) (he : P.ord z ≠ 0 → e = 1) (j : ℕ) :
    (⇑(u ^ e • Du))^[j] z = 0 ∨ P.ord z ≤ P.ord ((⇑(u ^ e • Du))^[j] z) := by
  have hu0 : u ≠ 0 := P.ne_zero_of_ord_ne (by simp [hu])
  have hur : P.Reg u := by simp [Place.Reg, hu]
  induction j with
  | zero => exact Or.inr le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with hzero | hle
    · exact Or.inl (by rw [hzero, map_zero])
    · let f := (⇑(u ^ e • Du))^[j] z
      have hfr : P.Reg f := hz.trans hle
      change _ = 0 ∨ P.ord z ≤ P.ord (u ^ e * Du f)
      by_cases h : P.ord z = 0
      · exact Or.inr (h.symm ▸ P.reg_mul (P.reg_pow hur e) (hreg f hfr))
      · have hf : P.ord f ≠ 0 := by
          change 0 ≤ P.ord z at hz
          change P.ord z ≤ P.ord f at hle
          omega
        obtain ⟨hDf, hDord⟩ := hexact f hf
        right
        rw [P.ord_mul (pow_ne_zero e hu0) hDf, P.ord_pow, he h, hu, hDord]
        change P.ord z ≤ P.ord f at hle
        omega

/-- The `d = 1` consequence of Proposition 3.1 in function-field form.
The logarithmic curve bound with the dimension of the coordinate span in the coefficient.
For a projectively constant tuple, both the height and the coefficient vanish. -/
theorem curve_logarithmic_bound {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] {n : ℕ}
    (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (hsub : NoVanishingSubsum Finset.univ x) :
    deg (lineDiv k x) ≤ ((Module.finrank k (Submodule.span k (Set.range x))).choose 2 : ℤ) *
      (2 * (genus k F : ℤ) - 2 + (marks k x).ncard) := by
  classical
  by_cases hq : Module.finrank k (Submodule.span k (Set.range x)) < 2
  · simp [deg_lineDiv_eq_zero_of_finrank_lt_two x hx hq, Nat.choose_eq_zero_of_lt hq]
  obtain ⟨t, C, ht, hC, hCt⟩ := exists_canonical_divisor k F
  obtain ⟨Dt, _, hscalar, hconst⟩ := exists_parameter_derivation_with_constants ht
  let D : Unit → Derivation k F F := fun _ ↦ Dt
  obtain ⟨c, w, hc, hli, hfil, hTpos, hTle, _⟩ :=
    exists_adapted_rows x hx hs hsub D (fun z hz ↦ hconst z (hz ())) (le_of_not_gt hq)
  obtain ⟨hminors, hminor, hscale⟩ := minor_relative x D c w hc hli hfil
  let T : ℕ := ∑ a, (w a).length
  let Q := minorQuotient D x c w 0
  let a (P : Place k F) := Finset.univ.inf' Finset.univ_nonempty fun i ↦ P.ord (x i)
  obtain ⟨hline, _, hm, hmarks, hnorm⟩ := projective_orders (k := k) x hx
  let M := placeCountDivisor (marks k x) hmarks
  have hlocal (P : Place k F) : lineDiv k x P ≤ (T : ℤ) * C P + (T : ℤ) * M P + P.ord Q := by
    obtain ⟨v, hv, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ P.ord (x i)) Finset.univ_nonempty
    have hva : P.ord (x v) = a P :=
      le_antisymm (Finset.le_inf' _ _ hmin) (Finset.inf'_le _ hv)
    let y := fun i ↦ x i / x v
    have hy : ∀ i, y i ≠ 0 := fun i ↦ div_ne_zero (hx i) (hx v)
    obtain ⟨hyr, hym⟩ := hnorm P v hva
    have hyv : P.ord (y v) = 0 := by simp [y, hx v]
    obtain ⟨u, hu⟩ := P.exists_ord_one
    obtain ⟨Du, hDu, _, hDureg, hDuexact⟩ := exists_uniformizer_derivation P u hu
    obtain ⟨hDt0, hDtord⟩ := hCt P u hu Du hDu
    let e : ℕ := if P ∈ marks k x then 1 else 0
    let h := u ^ e * Du t
    let D' : Unit → Derivation k F F := fun _ ↦ u ^ e • Du
    have hh : h ≠ 0 := mul_ne_zero
      (pow_ne_zero _ (P.ne_zero_of_ord_ne (by simp [hu]))) hDt0
    have hhord : P.ord h = (e : ℤ) + C P := by
      rw [P.ord_mul (left_ne_zero_of_mul hh) hDt0, P.ord_pow, hu, hDtord, mul_one]
    have hD' : (fun i ↦ h • D i) = D' := by
      funext i
      change (u ^ e * Du t) • Dt = u ^ e • Du
      rw [mul_smul, ← hscalar Du]
    have hrel := hscale (x v)⁻¹ h (inv_ne_zero (hx v)) hh v
    rw [hminors v] at hrel
    obtain ⟨hvminor, hvord⟩ := ord_normalized_minorQuotient P hx D c w hminor v hh hrel
    change minor (fun i ↦ h • D i) y c w v ≠ 0 at hvminor
    change P.ord (minorQuotient (fun i ↦ h • D i) y c w v) =
      P.ord (x v) + (T : ℤ) * P.ord h + P.ord Q at hvord
    rw [hD'] at hvminor hvord
    have hentries (i : Fin n) (j : Fin (n + 1)) :
        row D' y (c i) (w i) j = 0 ∨ P.ord (y j) ≤ P.ord (row D' y (c i) (w i) j) := by
      have he (hb : P.ord (y j) ≠ 0) : e = 1 := by
        have hj : 0 < P.ord (y j) := lt_of_le_of_ne (hyr j).1 (Ne.symm hb)
        simp [e, hym.mpr ⟨j, hj⟩]
      change row (fun _ : Unit ↦ u ^ e • Du) y (c i) (w i) j = 0 ∨ _
      rw [row_const_derivation]
      rcases ord_le_log_iterate P hu Du hDureg hDuexact (hyr j).1 he (w i).length with hz | hle
      · exact Or.inl (by rw [hz, smul_zero])
      · by_cases hc0 : c i j = 0
        · exact Or.inl (by simp [hc0])
        · exact Or.inr (by rwa [P.ord_smul hc0])
    have hlocal := le_ord_minorQuotient_of_columns P D' hy c w hvminor
      (fun j ↦ P.ord (y j)) hyv hentries
    simp only [sub_self, Finset.sum_const_zero] at hlocal
    rw [hvord, hva, hhord, mul_add] at hlocal
    have hM : M P = (e : ℤ) := by
      rw [placeCountDivisor_apply]
      by_cases hP : P ∈ marks k x <;> simp [e, hP]
    rw [hline, hM]
    change -a P ≤ (T : ℤ) * C P + (T : ℤ) * (e : ℤ) + P.ord Q
    change 0 ≤ a P + ((T : ℤ) * (e : ℤ) + (T : ℤ) * C P) + P.ord Q at hlocal
    omega
  have hsum := deg_le_of_local_orders (lineDiv k x) C ((T : ℤ) • M) (T : ℤ) Q
    (by simpa [zsmul_eq_mul] using hlocal)
  have hsum' : deg (lineDiv k x) ≤ (T : ℤ) * (deg C + (marks k x).ncard) := by
    simpa [M, zsmul_eq_mul, mul_add] using hsum
  have hT0 : (0 : ℤ) < T := by exact_mod_cast (show 0 < T from hTpos)
  have hbound := hsum'.trans (mul_le_mul_of_nonneg_left (add_le_add hC le_rfl) hT0.le)
  have hnonneg : 0 ≤ 2 * (genus k F : ℤ) - 2 + (marks k x).ncard :=
    nonneg_of_mul_nonneg_right (hm.trans hbound) hT0
  exact hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hTle) hnonneg)

end AbcDConjecture.LogDet
