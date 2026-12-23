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
public import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Wronskian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Extended.Granville.Adapt
import AbcDConjecture.Extended.Granville.Columns
import AbcDConjecture.Extended.Granville.Majorant
import AbcDConjecture.Extended.Granville.Omit
import AbcDConjecture.Extended.Granville.WrOrder
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Span.Defs

/-! # The local Wronskian bound for Proposition 6.1 -/

public section

namespace AbcDConjecture.Extended.Granville

open Vojta.Unbounded.Four Vojta.Unbounded.Four.LowGenus

/-- In the local calculation for Proposition 6.1, sorting and discarding one minimum bounds the
sum of the remaining orders by the Wronskian order plus the Granville weight. -/
theorem sorted_local_loss {k F : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] {n : ℕ} (x : Fin (n + 1) → F)
    (hs : ∑ i, x i = 0) (hd : Module.finrank k (Submodule.span k (Set.range x)) = n)
    (P : Place k F) (D : Derivation k F F) (hD : ∀ z, D z ≠ 0 → P.ord z - 1 ≤ P.ord (D z))
    (hW : wr D (fun j : Fin n ↦ x j.succ) ≠ 0) :
    let d := fun i ↦ P.ord (x i)
    ∑ j : Fin n, d (Tuple.sort d j.succ) ≤ P.ord (wr D (fun j : Fin n ↦ x j.succ)) +
      weight d := by
  classical
  let := FunctionField.placeTheory (k := k)
  intro d
  let e := Tuple.sort d
  let f (j : Fin n) := x (e j.succ)
  let a (j : Fin n) := d (e j.succ)
  have ha : Monotone a := fun _ _ hij ↦ (Tuple.monotone_sort d) (Fin.succ_le_succ_iff.mpr hij)
  obtain ⟨hf, hspan⟩ := independent_omit x hs hd e
  obtain ⟨y, hy, hys, hinc, hlow⟩ := exists_order_adapted P (fun _ ↦ P.van_sub_res) f hf a ha
    (fun _ ↦ le_rfl)
  have hmem (j : Fin n) : x j.succ ∈ Submodule.span k (Set.range y) := by
    rw [hys, show Submodule.span k (Set.range f) = _ from hspan]
    exact Submodule.subset_span ⟨j.succ, rfl⟩
  obtain ⟨c, hc⟩ := wr_of_mem_span D (fun j : Fin n ↦ x j.succ) y hmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hW (hc.trans (zero_smul _ _))
  have hyW : wr D y ≠ 0 := fun h ↦ hW (by rw [hc, h, smul_zero])
  have heq := (congrArg P.ord hc).trans (P.ord_smul hc0 _)
  rw [heq]
  exact (sorted_sum_le_of_majorant d (fun j ↦ P.ord (y j)) hinc hlow).trans
    (add_le_add_left (wr_order_lower P D hD y hy.ne_zero hyW) _)

end AbcDConjecture.Extended.Granville
