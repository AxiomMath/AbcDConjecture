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
public import AbcDConjecture.Extended.Five.Saturation
public import AbcDConjecture.Extended.Weights
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import AbcDConjecture.Geometry.LogDet.CanonicalDegree
import AbcDConjecture.Geometry.LogDet.CurveMinor
import AbcDConjecture.Geometry.LogDet.ProjectiveOrders
import AbcDConjecture.Geometry.LogDet.Relative
import AbcDConjecture.Geometry.LogDet.Rows
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Geometry.LogDet.Weight
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Logic.Function.Iterate
import Mathlib.RingTheory.Derivation.Basic

/-! # The deficient-span curve strata of Theorem 7.1 -/

namespace AbcDConjecture.Extended

open LogDet Vojta.Unbounded.Four

open scoped BigOperators

universe u v

/-- The weight only depends on differences of sorted orders. -/
private theorem weight_sub_const {n : ℕ} (d : Fin (n + 1) → ℤ) (a : ℤ) :
    weight (fun i ↦ d i - a) = weight d := by
  let f := fun i ↦ d i - a
  have hsort : f ∘ Tuple.sort d = f ∘ Tuple.sort f :=
    Tuple.comp_sort_eq_comp_iff_monotone.mpr fun _ _ hij ↦
      sub_le_sub_right (Tuple.monotone_sort d hij) a
  unfold weight
  change (∑ j : Fin n, _) = _
  rw [← hsort]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  funext i
  dsimp only [f, Function.comp_apply]
  congr 2
  omega

/-- A tuple with no spread in its orders has no weight. -/
private theorem weight_const (n : ℕ) (a : ℤ) : weight (fun _ : Fin (n + 1) ↦ a) = 0 := by
  unfold weight
  refine Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero ?_
  simpa only [Function.comp_apply, sub_self, Int.toNat_zero, zero_add, Fin.val_zero] using
    (Finset.inf'_le (fun i : Fin (j.val + 1) ↦ i.val) (Finset.mem_univ 0))

/-- Reducing a regular zero sum with a unit coordinate leaves at least one other unit. -/
private theorem exists_other_order_zero {k : Type u} {F : Type v} {J : Type*}
    [Field k] [Field F] [Algebra k F] [IsCurve k F] [PlaceTheory.{u, v} k] [Fintype J]
    (P : Place k F) (y : J → F)
    (hy : ∀ i, y i ≠ 0) (hyreg : ∀ i, P.Reg (y i)) (hs : ∑ i, y i = 0)
    (v : J) (hv : P.ord (y v) = 0) : ∃ j, j ≠ v ∧ P.ord (y j) = 0 := by
  classical
  let z : J → P.O := fun i ↦ ⟨y i, hyreg i⟩
  have hsum : ∑ i, z i = 0 := by
    apply Subtype.val_injective
    change P.O.val (∑ i, z i) = P.O.val 0
    rw [map_sum, map_zero]
    exact hs
  have hres : ∑ i, P.resHom (z i) = 0 := by rw [← map_sum, hsum, map_zero]
  by_contra! h
  rw [Finset.sum_eq_single v] at hres
  · exact (P.res_ne_zero_iff.mpr ⟨hy v, hv⟩) hres
  · intro j _ hj
    exact not_ne_iff.mp fun hj' ↦ h j hj (P.res_ne_zero_iff.mp hj').2
  · simp

/-- Euler differentiation preserves the order bound of a regular input. -/
private theorem ord_le_euler_iterate {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {u : F} (hu : P.ord u = 1) (Du : Derivation k F F)
    (hreg : ∀ f, P.Reg f → P.Reg (Du f))
    (hexact : ∀ f, P.ord f ≠ 0 → Du f ≠ 0 ∧ P.ord (Du f) = P.ord f - 1)
    {z : F} (hz : P.Reg z) (j : ℕ) :
    (⇑(u • Du))^[j] z = 0 ∨ P.ord z ≤ P.ord ((⇑(u • Du))^[j] z) := by
  induction j with
  | zero => exact Or.inr le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with hzero | hle
    · exact Or.inl (by rw [hzero, map_zero])
    · let f := (⇑(u • Du))^[j] z
      change P.ord z ≤ P.ord f at hle
      change _ = 0 ∨ P.ord z ≤ P.ord (u * Du f)
      by_cases h : P.ord z = 0
      · exact Or.inr (h.symm ▸ P.reg_mul (by simp [Place.Reg, hu]) (hreg f (hz.trans hle)))
      · have hpos : 0 < P.ord z := lt_of_le_of_ne hz (Ne.symm h)
        obtain ⟨hDf, hDord⟩ := hexact f (hpos.trans_le hle).ne'
        right
        rw [P.ord_mul (P.ne_zero_of_ord_ne (by simp [hu])) hDf, hu, hDord]
        omega

/-- Ordinary derivatives bound the local loss by the total order; Euler derivatives, which
preserve each normalized column's order, bound it by the total row length. -/
private theorem local_minor_loss {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}
    (P : Place k F) {u : F} (hu : P.ord u = 1) (Du : Derivation k F F)
    (hreg : ∀ f, P.Reg f → P.Reg (Du f))
    (hexact : ∀ f, P.ord f ≠ 0 → Du f ≠ 0 ∧ P.ord (Du f) = P.ord f - 1)
    (y : Fin (n + 1) → F) (hy : ∀ i, y i ≠ 0) (hyreg : ∀ i, P.Reg (y i))
    (v : Fin (n + 1)) (hv : P.ord (y v) = 0) (c : Fin n → Fin (n + 1) → k)
    (w : Fin n → List Unit)
    (hord : minor (fun _ : Unit ↦ Du) y c w v ≠ 0)
    (hlog : minor (fun _ : Unit ↦ u • Du) y c w v ≠ 0) :
    -(∑ i, P.ord (y i)) ≤ P.ord (minorQuotient (fun _ : Unit ↦ Du) y c w v) ∧
      0 ≤ P.ord (minorQuotient (fun _ : Unit ↦ u • Du) y c w v) := by
  have hordEntry (i : Fin n) (j : Fin (n + 1)) :
      row (fun _ : Unit ↦ Du) y (c i) (w i) j = 0 ∨
        0 ≤ P.ord (row (fun _ : Unit ↦ Du) y (c i) (w i) j) := by
    right
    change P.Reg (row (fun _ : Unit ↦ Du) y (c i) (w i) j)
    rw [row_const_derivation, Algebra.smul_def]
    apply P.reg_mul (P.reg_algebraMap _)
    generalize (w i).length = l
    induction l with
    | zero => exact hyreg j
    | succ l ih => rw [Function.iterate_succ_apply']; exact hreg _ ih
  have hlogEntry (i : Fin n) (j : Fin (n + 1)) :
      row (fun _ : Unit ↦ u • Du) y (c i) (w i) j = 0 ∨
        P.ord (y j) ≤ P.ord (row (fun _ : Unit ↦ u • Du) y (c i) (w i) j) := by
    rw [row_const_derivation]
    rcases ord_le_euler_iterate P hu Du hreg hexact (hyreg j) (w i).length with hz | hle
    · exact Or.inl (by rw [hz, smul_zero])
    · by_cases hc0 : c i j = 0
      · exact Or.inl (by simp [hc0])
      · exact Or.inr (by rwa [P.ord_smul hc0])
  constructor
  · simpa only [zero_sub, Finset.sum_neg_distrib] using
      le_ord_minorQuotient_of_columns P _ hy c w hord (fun _ ↦ 0) rfl hordEntry
  · simpa only [sub_self, Finset.sum_const_zero] using
      le_ord_minorQuotient_of_columns P _ hy c w hlog (fun j ↦ P.ord (y j)) hv hlogEntry

/-- The determinant with `q - 1` positive-order rows gives the exact layer bound up to its row
weight when that weight is at most the saturation threshold. In the proof of Theorem 7.1 this
applies to both the rank-two and the rank-three strata of five-coordinate curves. -/
public theorem deficient_curve_weight_bound
    {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F]
    {n : ℕ} (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (hsub : NoVanishingSubsum Finset.univ x) :
    let q := Module.finrank k (Submodule.span k (Set.range x))
    2 ≤ q → q.choose 2 ≤ n - 1 → ∃ T : ℕ, 1 ≤ T ∧ T ≤ q.choose 2 ∧
      deg (lineDiv k x) ≤ (T : ℤ) * (2 * (genus k F : ℤ) - 2) +
        ∑ᶠ P : Place k F, ((min T (weight (fun i ↦ P.ord (x i)))) : ℤ) := by
  classical
  intro q hq hcut
  let : PlaceTheory k := FunctionField.placeTheory
  obtain ⟨t, C, ht, hC, hCt⟩ := exists_canonical_divisor k F
  obtain ⟨Dt, _, hscalar, hconst⟩ := exists_parameter_derivation_with_constants ht
  let D : Unit → Derivation k F F := fun _ ↦ Dt
  obtain ⟨c, w, hc, hli, hfil, hTpos, hTle, _⟩ :=
    exists_adapted_rows x hx hs hsub D (fun z hz ↦ hconst z (hz ())) hq
  obtain ⟨hminors, hminor, hscale⟩ := minor_relative x D c w hc hli hfil
  let T : ℕ := ∑ i, (w i).length
  have hTcut : T ≤ n - 1 := hTle.trans hcut
  have hn : 1 ≤ n := by omega
  let Q := minorQuotient D x c w 0
  let a (P : Place k F) := Finset.univ.inf' Finset.univ_nonempty fun i ↦ P.ord (x i)
  obtain ⟨hline, _, _, hmarks, hnorm⟩ := projective_orders (k := k) x hx
  let b (P : Place k F) : ℤ := min T (weight (fun i ↦ P.ord (x i)))
  have hbmem (P : Place k F) (hb : b P ≠ 0) : P ∈ hmarks.toFinset := by
    refine hmarks.mem_toFinset.mpr ?_
    by_contra hP
    have he : (fun i ↦ P.ord (x i)) = fun _ ↦ P.ord (x 0) := by
      funext i
      exact not_ne_iff.mp fun hi ↦ hP ⟨i, 0, hi⟩
    exact hb (by simp [b, he, weight_const])
  let E : Divisor k F := Finsupp.onFinset hmarks.toFinset b hbmem
  have hE (P : Place k F) : E P = b P := rfl
  have hdegE : deg E = ∑ᶠ P, b P := by
    rw [deg_eq_sum E (fun P hP ↦ hbmem P (Finsupp.mem_support_iff.mp hP)),
      finsum_eq_finsetSum_of_support_subset b (fun P hP ↦ hbmem P hP)]
    simp only [hE]
  have hlocal (P : Place k F) : lineDiv k x P ≤ (T : ℤ) * C P + E P + P.ord Q := by
    obtain ⟨v, _, hva⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ P.ord (x i))
    change a P = P.ord (x v) at hva
    let y (i : Fin (n + 1)) := x i / x v
    have hy (i) : y i ≠ 0 := div_ne_zero (hx i) (hx v)
    have hyreg := (hnorm P v hva.symm).1
    have hyv : P.ord (y v) = 0 := by simp [y, hx v]
    have hysum : ∑ i, y i = 0 := by simp only [y, ← Finset.sum_div, hs, zero_div]
    obtain ⟨j, hj, hjord⟩ :=
      exists_other_order_zero P y hy (fun i ↦ (hyreg i).1) hysum v hyv
    obtain ⟨u, hu⟩ := P.exists_ord_one
    have hu0 := P.ne_zero_of_ord_ne (show P.ord u ≠ 0 by simp [hu])
    obtain ⟨Du, hDu, _, hDureg, hDuexact⟩ := exists_uniformizer_derivation P u hu
    obtain ⟨hDt0, hDtord⟩ := hCt P u hu Du hDu
    -- The ordinary and logarithmic quotients use the same global minor.
    have hscaled (h : F) (hh : h ≠ 0) :
        minor (fun i ↦ h • D i) y c w v ≠ 0 ∧
          P.ord (minorQuotient (fun i ↦ h • D i) y c w v) =
            a P + (T : ℤ) * P.ord h + P.ord Q := by
      have hrel := hscale (x v)⁻¹ h (inv_ne_zero (hx v)) hh v
      rw [hminors v] at hrel
      rw [hva]
      exact ord_normalized_minorQuotient P hx D c w hminor v hh hrel
    let Du' : Unit → Derivation k F F := fun _ ↦ Du
    let Dl : Unit → Derivation k F F := fun _ ↦ u • Du
    have heq : (fun i ↦ (Du t) • D i) = Du' := funext fun _ ↦ (hscalar Du).symm
    have heql : (fun i ↦ (u * Du t) • D i) = Dl := by
      funext i
      change (u * Du t) • Dt = u • Du
      rw [mul_smul, ← hscalar Du]
    obtain ⟨hordMinor, hord⟩ := hscaled (Du t) hDt0
    obtain ⟨hlogMinor, hlog⟩ := hscaled (u * Du t) (mul_ne_zero hu0 hDt0)
    rw [heq] at hordMinor hord
    rw [hDtord] at hord
    rw [heql] at hlogMinor hlog
    rw [P.ord_mul hu0 hDt0, hu, hDtord, mul_add, mul_one] at hlog
    obtain ⟨hsumLoss, hweightLoss⟩ :=
      local_minor_loss P hu Du hDureg hDuexact y hy (fun i ↦ (hyreg i).1) v hyv c w
        hordMinor hlogMinor
    change -(∑ i, P.ord (y i)) ≤ P.ord (minorQuotient Du' y c w v) at hsumLoss
    change 0 ≤ P.ord (minorQuotient Dl y c w v) at hweightLoss
    rw [hord] at hsumLoss
    rw [hlog] at hweightLoss
    let d (i : Fin (n + 1)) := (P.ord (y i)).toNat
    have hd (i) : (d i : ℤ) = P.ord (y i) := Int.toNat_of_nonneg (hyreg i).1
    have hsaturation := min_sum_le_weight hn d
      ⟨j, v, hj, by simp [d, hjord], by simp [d, hyv]⟩
    have hor (i) : P.ord (y i) = P.ord (x i) - a P := (hyreg i).2
    have hnormalize : weight (fun i ↦ (d i : ℤ)) = weight (fun i ↦ P.ord (x i)) := by
      simpa only [hd, hor] using weight_sub_const (fun i ↦ P.ord (x i)) (a P)
    have hmin : min T (∑ j, d j) ≤ min T (weight (fun i ↦ P.ord (x i))) :=
      le_min (min_le_left _ _) ((min_le_min_right _ hTcut).trans (hnormalize ▸ hsaturation))
    have hcast : min (T : ℤ) (∑ j, P.ord (y j)) ≤ b P := by
      have he : ((∑ j, d j : ℕ) : ℤ) = ∑ j, P.ord (y j) := by simp [Nat.cast_sum, hd]
      dsimp only [b]
      rw [← he, ← Nat.cast_min, ← Nat.cast_min]
      exact Int.ofNat_le.mpr hmin
    rw [hE, hline]
    change -a P ≤ _
    omega
  refine ⟨T, hTpos, hTle, ?_⟩
  have hsum := deg_le_of_local_orders (lineDiv k x) C E (T : ℤ) Q hlocal
  rw [hdegE] at hsum
  exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left hC (Int.natCast_nonneg T)) _)

end AbcDConjecture.Extended
