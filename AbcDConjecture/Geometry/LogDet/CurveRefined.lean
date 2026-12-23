/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Geometry.LogDet.CanonicalDegree
import AbcDConjecture.Geometry.LogDet.CurveMinor
import AbcDConjecture.Geometry.LogDet.LocalLoss
import AbcDConjecture.Geometry.LogDet.ProjectiveOrders
import AbcDConjecture.Geometry.LogDet.Relation
import AbcDConjecture.Geometry.LogDet.RelationRank
import AbcDConjecture.Geometry.LogDet.Relative
import AbcDConjecture.Geometry.LogDet.Rows
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Geometry.LogDet.Weight
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! # The Wronskian bound counting zeros of each individual section -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

/-- There are `n` distinct row lengths in `Fin n`: equal lengths give equal words, and
constant relation vectors would then make the corresponding rows proportional. -/
private theorem sum_lengths_eq_choose {k F : Type*} [Field k] [Field F] [Algebra k F]
    {n : ℕ} (D : Derivation k F F) (x : Fin (n + 1) → F) (c : Fin n → Fin (n + 1) → k)
    (w : Fin n → List Unit) (hc : ∀ a, ∃ b, ∀ j, c a j = b)
    (hli : LinearIndependent F (fun a ↦ row (fun _ : Unit ↦ D) x (c a) (w a)))
    (hlen : ∀ a, (w a).length ≤ n - 1) : (∑ a, (w a).length) = n.choose 2 := by
  classical
  let r (a : Fin n) := row (fun _ : Unit ↦ D) x (c a) (w a)
  let e (a : Fin n) : Fin n := ⟨(w a).length, by
    have := hlen a
    have := a.isLt
    omega⟩
  have he : Function.Injective e := by
    intro a b hab
    by_contra hne
    have hw : w a = w b := List.length_injective (congrArg Fin.val hab)
    obtain ⟨s, hs⟩ := hc a
    obtain ⟨t, ht⟩ := hc b
    have hmul : algebraMap k F t • r a = algebraMap k F s • r b := by
      funext j
      simp only [r, Pi.smul_apply, smul_eq_mul]
      simp only [row, hs j, ht j, hw, Algebra.smul_def]
      ac_rfl
    have ht0 : algebraMap k F t = 0 := by
      apply hli.eq_zero_of_smul_mem_span a
      rw [hmul]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨b, by simpa using Ne.symm hne, rfl⟩
    apply hli.ne_zero b
    funext j
    simp only [row, ht j, Algebra.smul_def, ht0, zero_mul, Pi.zero_apply]
  let p := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he, rfl⟩)
  calc
    (∑ a, (w a).length) = ∑ a : Fin n, a.val := Equiv.sum_comp p Fin.val
    _ = n.choose 2 := by
      change (∑ a : Fin n, id a.val) = _
      rw [← Finset.sum_range id]
      simp only [id_eq, Finset.sum_range_id, Nat.choose_two_right]

/-- The loss from each column is zero unless its normalized coordinate vanishes, in which
case an iterate of length at most `N` loses at most `N` orders. -/
private theorem local_column_loss {k F : Type*} [Field k] [Field F] [Algebra k F] {n N : ℕ}
    (P : Place k F) (D : Derivation k F F) (hD : ∀ f, P.Reg f → P.Reg (D f))
    (y : Fin (n + 1) → F) (hy : ∀ j, y j ≠ 0) (hreg : ∀ j, P.Reg (y j))
    (v : Fin (n + 1)) (hv : P.ord (y v) = 0)
    (c : Fin n → Fin (n + 1) → k) (w : Fin n → List Unit) (hw : ∀ a, (w a).length ≤ N)
    (hm : minor (fun _ : Unit ↦ D) y c w v ≠ 0) :
    (∑ j, if 0 < P.ord (y j) then -(N : ℤ) else 0) ≤
      P.ord (minorQuotient (fun _ : Unit ↦ D) y c w v) := by
  let l (j : Fin (n + 1)) := max 0 (P.ord (y j) - (N : ℤ))
  have hlv : l v = 0 := by simp [l, hv]
  have hA (a : Fin n) (j : Fin (n + 1)) : row (fun _ : Unit ↦ D) y (c a) (w a) j = 0 ∨
      l j ≤ P.ord (row (fun _ : Unit ↦ D) y (c a) (w a) j) := by
    rw [row_const_derivation]
    by_cases hci : c a j = 0
    · simp [hci]
    · rw [P.ord_smul hci]
      exact (local_loss P D hD (hy j) (hreg j) (hw a)).imp_left fun e ↦ by rw [e, smul_zero]
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_)
    (le_ord_minorQuotient_of_columns P (fun _ : Unit ↦ D) hy c w hm l hlv hA)
  dsimp only [l]
  split
  · omega
  · omega

/-- The placewise column-loss estimates sum to the refined bound for any canonical
parameter and divisor witness. -/
private theorem curve_individual_bound_of_canonical {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (hq : Module.finrank k (Submodule.span k (Set.range x)) = n)
    {t : F} {C : Divisor k F} (ht : Transcendental k t) (hdegC : deg C ≤ 2 * (genus k F : ℤ) - 2)
    (hC : ∀ (P : Place k F) (u : F), P.ord u = 1 → ∀ D : Derivation k F F, D u = 1 →
      D t ≠ 0 ∧ P.ord (D t) = C P) :
    deg (lineDiv k x) ≤ ((n : ℤ) - 1) * ((n : ℤ) * ((genus k F : ℤ) - 1) +
      ∑ j, (Set.ncard {P : Place k F | ∃ i, P.ord (x i) < P.ord (x j)} : ℤ)) := by
  classical
  have hq' : Module.finrank k (Submodule.span k (Set.range x)) =
      Fintype.card (Fin (n + 1)) - 1 := by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hq
  obtain ⟨hconstant, hsub⟩ := (relation_rank k x).2 ⟨0⟩ hs hq'
  obtain ⟨D, _, hscale, hconst⟩ := exists_parameter_derivation_with_constants ht
  let Dt : Unit → Derivation k F F := fun _ ↦ D
  obtain ⟨c, w, hc, hli, hfil, _, _, hlen⟩ := exists_adapted_rows x hx hs hsub Dt
    (fun z hz ↦ hconst z (hz ())) (hq.symm ▸ hn)
  have hlen' (a : Fin n) : (w a).length ≤ n - 1 := by simpa only [hq] using hlen a
  have hT := sum_lengths_eq_choose D x c w (fun a ↦ hconstant _ (hc a)) hli hlen'
  obtain ⟨hminor, hminor0, hrelative⟩ := minor_relative x Dt c w hc hli hfil
  let Q := minorQuotient Dt x c w 0
  let a (P : Place k F) := Finset.univ.inf' Finset.univ_nonempty fun i ↦ P.ord (x i)
  obtain ⟨hcoeff, _, _, hmarks, hnorm⟩ := projective_orders (k := k) x hx
  let Z (j : Fin (n + 1)) := {P : Place k F | ∃ i, P.ord (x i) < P.ord (x j)}
  have hZ (j : Fin (n + 1)) : (Z j).Finite :=
    hmarks.subset fun _ ⟨i, hi⟩ ↦ ⟨i, j, hi.ne⟩
  -- Record the loss as a divisor so degree can sum each column's count separately.
  let E : Divisor k F := ((n : ℤ) - 1) • ∑ j, placeCountDivisor (Z j) (hZ j)
  have hN : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hlocal (P : Place k F) :
      lineDiv k x P ≤ (n.choose 2 : ℤ) * C P + E P + P.ord Q := by
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ P.ord (x j))
    change a P = P.ord (x v) at hv
    let y (j : Fin (n + 1)) := x j / x v
    have hy (j : Fin (n + 1)) : y j ≠ 0 := div_ne_zero (hx j) (hx v)
    have hyreg := (hnorm P v hv.symm).1
    have hyv : P.ord (y v) = 0 := by simp [y, hx v]
    have hZord (j : Fin (n + 1)) : 0 < P.ord (y j) ↔ P ∈ Z j := by
      rw [(hyreg j).2, sub_pos]
      exact ⟨fun h ↦ ⟨v, hv.symm.trans_lt h⟩, fun ⟨i, hi⟩ ↦
        (Finset.inf'_le (fun l ↦ P.ord (x l)) (Finset.mem_univ i)).trans_lt hi⟩
    obtain ⟨u, hu⟩ := P.exists_ord_one
    obtain ⟨Du, hDu, _, hreg, _⟩ := exists_uniformizer_derivation P u hu
    obtain ⟨hdt, hdtord⟩ := hC P u hu Du hDu
    have hm := hrelative (x v)⁻¹ (Du t) (inv_ne_zero (hx v)) hdt v
    rw [hminor v] at hm
    obtain ⟨hnz, ho⟩ := ord_normalized_minorQuotient P hx Dt c w hminor0 v hdt hm
    have heq : (fun i : Unit ↦ (Du t) • Dt i) = fun _ : Unit ↦ Du := by
      funext i
      exact (hscale Du).symm
    rw [heq] at hnz ho
    have hloss := local_column_loss P Du hreg y hy (fun j ↦ (hyreg j).1) v hyv c w hlen' hnz
    rw [ho, hT, hdtord, ← hv] at hloss
    have hE : (∑ j, if 0 < P.ord (y j) then -((n - 1 : ℕ) : ℤ) else 0) = -E P := by
      simp only [hN, hZord, E, Finsupp.smul_apply, zsmul_eq_mul, Int.cast_id,
        Finsupp.finsetSum_apply, placeCountDivisor_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : P ∈ Z j
      · simp only [ite_eq_left hj, mul_one]
      · simp only [ite_eq_right hj, mul_zero, neg_zero]
    rw [hE] at hloss
    have hLP : lineDiv k x P = -a P := hcoeff P
    change -E P ≤ a P + (n.choose 2 : ℤ) * C P + P.ord Q at hloss
    rw [hLP]
    omega
  have hbound := deg_le_of_local_orders (lineDiv k x) C E (n.choose 2 : ℤ) Q hlocal
  have hweight : (n.choose 2 : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
    have h : n.choose 2 * 2 = n * (n - 1) := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1
    simpa only [Nat.cast_mul, Nat.cast_ofNat, hN] using congrArg (fun a : ℕ ↦ (a : ℤ)) h
  calc
    deg (lineDiv k x) ≤ (n.choose 2 : ℤ) * deg C + deg E := hbound
    _ ≤ (n.choose 2 : ℤ) * (2 * (genus k F : ℤ) - 2) + deg E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hdegC (Int.natCast_nonneg _)) _
    _ = ((n : ℤ) - 1) * ((n : ℤ) * ((genus k F : ℤ) - 1) + ∑ j, ((Z j).ncard : ℤ)) := by
      simp only [E, map_zsmul, zsmul_eq_mul, Int.cast_id, map_sum, deg_placeCountDivisor]
      rw [show 2 * (genus k F : ℤ) - 2 = 2 * ((genus k F : ℤ) - 1) by ring,
        ← mul_assoc, hweight]
      ring

/-- Bound the loss of order in each column separately before summing over the places. -/
theorem curve_individual_bound {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (hq : Module.finrank k (Submodule.span k (Set.range x)) = n) :
    deg (lineDiv k x) ≤ ((n : ℤ) - 1) * ((n : ℤ) * ((genus k F : ℤ) - 1) +
      ∑ j, (Set.ncard {P : Place k F | ∃ i, P.ord (x i) < P.ord (x j)} : ℤ)) := by
  obtain ⟨t, C, ht, hdegC, hC⟩ := exists_canonical_divisor k F
  exact curve_individual_bound_of_canonical n hn x hx hs hq ht hdegC hC

end AbcDConjecture.LogDet
