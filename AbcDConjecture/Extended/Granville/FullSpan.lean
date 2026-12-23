/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Weights
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import AbcDConjecture.Extended.Granville.Derivation
import AbcDConjecture.Extended.Granville.Local
import AbcDConjecture.Extended.Granville.Omit
import AbcDConjecture.Geometry.LogDet.CanonicalDegree
import AbcDConjecture.Geometry.LogDet.CurveMinor
import AbcDConjecture.Geometry.LogDet.ProjectiveOrders
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Green.Cofactors
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Wronskian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Proposition 6.1: the full-span curve inequality with local weights -/

namespace AbcDConjecture.Extended

open Vojta.Unbounded.Four Vojta.Unbounded.Four.LowGenus LogDet Granville
open scoped BigOperators

/-- Proposition 6.1, in the full-span function-field form of Granville's Theorem 1.2.
In particular this covers the four coordinates of §6 and the five coordinates of §7. -/
public theorem fullSpan_weight_bound {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] {n : ℕ} (hn : 2 ≤ n)
    (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0) (hs : ∑ i, x i = 0)
    (hd : Module.finrank k (Submodule.span k (Set.range x)) = n) :
    deg (lineDiv k x) ≤ (n.choose 2 : ℤ) * (2 * (genus k F : ℤ) - 2) +
      ∑ᶠ P : Place k F, (weight (fun i ↦ P.ord (x i)) : ℤ) := by
  classical
  obtain ⟨t, C, ht, hdegC, hC⟩ := exists_canonical_divisor k F
  obtain ⟨D, _, hscale, hconst⟩ := exists_parameter_derivation_with_constants ht
  let f (j : Fin n) := x j.succ
  have hf : LinearIndependent k f := (independent_omit x hs hd (Equiv.refl _)).1
  let W := wr D f
  have hW : W ≠ 0 := Green.wr_ne_zero_of_linearIndependent D hconst hf
  let X : F := ∏ i, x i
  have hX : X ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hx i)
  let Q := W / X
  obtain ⟨hcoeff, _, _, hmarks, _⟩ := projective_orders (k := k) x hx
  -- Outside the marked set the orders are all equal, so every local minimum is zero.
  let w (P : Place k F) : ℤ := weight (fun i ↦ P.ord (x i))
  have hw : (Function.support w).Finite := hmarks.subset (by
    intro P hP
    by_contra hmark
    apply hP
    have heq (i : Fin (n + 1)) : P.ord (x i) = P.ord (x 0) :=
      not_ne_iff.mp (fun h ↦ hmark ⟨i, 0, h⟩)
    have hd' : (fun i ↦ P.ord (x i)) = fun _ ↦ P.ord (x 0) := funext heq
    change (weight (fun i ↦ P.ord (x i)) : ℤ) = 0
    rw [hd']
    suffices weight (fun _ : Fin (n + 1) ↦ P.ord (x 0)) = 0 by exact_mod_cast this
    unfold weight
    apply Finset.sum_eq_zero
    intro j _
    apply Nat.eq_zero_of_le_zero
    exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (j.val + 1)))).trans_eq (by simp))
  let E : Divisor k F := Finsupp.ofSupportFinite w hw
  have hE : deg E = ∑ᶠ P, w P := by
    rw [deg_apply]
    exact (finsum_eq_finsetSum_of_support_subset w (s := E.support)
      (fun P hP ↦ Finsupp.mem_support_iff.mpr (show E P ≠ 0 from hP))).symm
  have hlocal (P : Place k F) : lineDiv k x P ≤ (n.choose 2 : ℤ) * C P + E P + P.ord Q := by
    obtain ⟨u, hu⟩ := P.exists_ord_one
    obtain ⟨Du, hDu, _, hreg, hdiff⟩ := exists_uniformizer_derivation P u hu
    obtain ⟨hh, hordh⟩ := hC P u hu Du hDu
    have hstep (z : F) (_ : Du z ≠ 0) : P.ord z - 1 ≤ P.ord (Du z) := by
      by_cases hz : P.ord z = 0
      · have h : 0 ≤ P.ord (Du z) := hreg z hz.ge
        omega
      · exact (hdiff z hz).2.ge
    have hwr : wr Du f = (Du t) ^ (n.choose 2) * W := calc
      wr Du f = wr ((Du t) • D) f := congrArg (fun D' ↦ wr D' f) (hscale Du)
      _ = _ := wr_smul_derivation D (Du t) f
    have hnonzero : wr Du f ≠ 0 := hwr ▸ mul_ne_zero (pow_ne_zero _ hh) hW
    have hloss := sorted_local_loss x hs hd P Du hstep hnonzero
    let d (i : Fin (n + 1)) := P.ord (x i)
    let e := Tuple.sort d
    have hmin : Finset.univ.inf' Finset.univ_nonempty d = d (e 0) := by
      apply le_antisymm (Finset.inf'_le d (Finset.mem_univ (e 0)))
      apply Finset.le_inf'
      intro i _
      obtain ⟨j, rfl⟩ := e.surjective i
      exact Tuple.monotone_sort d (Fin.zero_le j)
    have hsum : ∑ i, d i = d (e 0) + ∑ j : Fin n, d (e j.succ) := by
      rw [← Equiv.sum_comp e d, Fin.sum_univ_succ]
    have hordX : P.ord X = ∑ i, d i := by
      have hprod (s : Finset (Fin (n + 1))) : P.ord (∏ i ∈ s, x i) = ∑ i ∈ s, d i := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi,
            P.ord_mul (hx i) (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hx j)), ih]
      exact hprod Finset.univ
    have hordQ : P.ord Q = P.ord W - ∑ i, d i := by
      rw [show Q = W / X from rfl, P.ord_div hW hX, hordX]
    change (∑ j : Fin n, d (e j.succ)) ≤ P.ord (wr Du f) + w P at hloss
    rw [hwr, P.ord_mul (pow_ne_zero _ hh) hW, P.ord_pow, hordh] at hloss
    rw [show lineDiv k x P = -Finset.univ.inf' Finset.univ_nonempty d from hcoeff P, hmin, hordQ]
    change -d (e 0) ≤ (n.choose 2 : ℤ) * C P + w P + (P.ord W - ∑ i, d i)
    omega
  have hT : 0 ≤ (n.choose 2 : ℤ) := by exact_mod_cast (Nat.choose_pos hn).le
  -- Summing the local inequalities drops the principal divisor of Q.
  calc
    deg (lineDiv k x) ≤ (n.choose 2 : ℤ) * deg C + deg E :=
      deg_le_of_local_orders (lineDiv k x) C E (n.choose 2 : ℤ) Q hlocal
    _ ≤ (n.choose 2 : ℤ) * (2 * (genus k F : ℤ) - 2) + deg E :=
      add_le_add_left (mul_le_mul_of_nonneg_left hdegC hT) _
    _ = _ := by rw [hE]

end AbcDConjecture.Extended
