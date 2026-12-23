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
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.RingTheory.SimpleRing.Basic

/-! # Order-adapted bases for Proposition 6.1 -/

public section

namespace AbcDConjecture.Extended.Granville

open Vojta.Unbounded.Four

private theorem span_range_add_pivot {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    (g : ι → F) (c : ι → k) (i : ι) (hc : c i = 0) :
    Submodule.span k (Set.range (g + (c · • g i))) = Submodule.span k (Set.range g) := by
  let b := g + (c · • g i)
  have hbi : b i = g i := by simp [b, hc]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨j, rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · rintro _ ⟨j, rfl⟩
    have hp : g i ∈ Submodule.span k (Set.range b) :=
      Submodule.subset_span ⟨i, hbi⟩
    have hj : b j ∈ Submodule.span k (Set.range b) := Submodule.subset_span ⟨j, rfl⟩
    change g j ∈ Submodule.span k (Set.range b)
    simpa only [b, Pi.add_apply, add_sub_cancel_right] using
      (Submodule.sub_mem _ hj (Submodule.smul_mem _ (c j) hp))

private theorem ord_residue_elimination {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (hres : ∀ z, P.Reg z → P.Van (z - algebraMap k F (P.res z)))
    {v w : F} (hv : v ≠ 0) (hw : w ≠ 0) (hle : P.ord v ≤ P.ord w)
    (hq : w / v - algebraMap k F (P.res (w / v)) ≠ 0) :
    P.ord v < P.ord ((w / v - algebraMap k F (P.res (w / v))) * v) ∧
    P.ord w ≤ P.ord ((w / v - algebraMap k F (P.res (w / v))) * v) := by
  let z := w / v
  let q := z - algebraMap k F (P.res z)
  have hzv : z * v = w := div_mul_cancel₀ w hv
  have hz : P.ord w = P.ord z + P.ord v :=
    hzv ▸ P.ord_mul (div_ne_zero hw hv) hv
  have hreg : P.Reg z := by
    change 0 ≤ P.ord z
    omega
  have hqpos : 0 < P.ord q := (hres z hreg).resolve_left hq
  change P.ord v < P.ord (q * v) ∧ P.ord w ≤ P.ord (q * v)
  have hlt : P.ord v < P.ord (q * v) := by
    rw [P.ord_mul (x := q) hq hv]
    omega
  refine ⟨hlt, ?_⟩
  by_cases heq : P.ord w = P.ord v
  · exact heq.symm ▸ hlt.le
  · have hzpos : 0 < P.ord z := by omega
    have ha : P.res z = 0 := by
      -- A nonzero constant cannot be the sum of two terms of positive order.
      by_contra hne
      have hsum : z + -q = algebraMap k F (P.res z) := by
        dsimp [q]
        rw [← sub_eq_add_neg, sub_sub_cancel]
      have hneg : P.ord (-q) = P.ord q := by
        have hminus : algebraMap k F (-1) ≠ 0 := by
          rw [map_neg, map_one]
          exact neg_ne_zero.mpr one_ne_zero
        calc
          P.ord (-q) = P.ord (algebraMap k F (-1) * q) := by
            rw [map_neg, map_one, neg_one_mul]
          _ = P.ord q := by rw [P.ord_mul hminus hq, P.ord_algebraMap, zero_add]
      have hsum_ne : z + -q ≠ 0 := by
        rw [hsum, map_ne_zero_iff _ (algebraMap k F).injective]
        exact hne
      have hmin := P.min_ord_le hsum_ne
      rw [hsum, P.ord_algebraMap, hneg] at hmin
      exact (not_lt_of_ge hmin) (lt_min hzpos hqpos)
    have hqz : q = z := by simp [q, ha]
    rw [hqz, hzv]

/-- At a place with residue field the ground field, echelonization preserves ordered lower bounds
and produces a basis with strictly increasing orders, as needed in Proposition 6.1. -/
theorem exists_order_adapted {k F : Type*} [Field k]
    [Field F] [Algebra k F] (P : Place k F)
    (hres : ∀ z, P.Reg z → P.Van (z - algebraMap k F (P.res z))) {n : ℕ}
    (f : Fin n → F) (hf : LinearIndependent k f) (d : Fin n → ℤ) (hd : Monotone d)
    (hord : ∀ j, d j ≤ P.ord (f j)) :
    ∃ y : Fin n → F, LinearIndependent k y ∧
      Submodule.span k (Set.range y) = Submodule.span k (Set.range f) ∧
      StrictMono (fun j ↦ P.ord (y j)) ∧ ∀ j, d j ≤ P.ord (y j) := by
  induction n with
  | zero =>
    exact ⟨f, hf, rfl, fun {i} _ _ ↦ Fin.elim0 i, hord⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := Finite.exists_min (fun j ↦ P.ord (f j))
    let e := Equiv.swap (0 : Fin (n + 1)) p
    let g := f ∘ e
    have hg : LinearIndependent k g := hf.comp e e.injective
    have hgrange : Set.range g = Set.range f := e.surjective.range_comp f
    have hg0 : g 0 = f p := by simp [g, e]
    have hmin (j : Fin (n + 1)) : P.ord (g 0) ≤ P.ord (g j) :=
      hg0.symm ▸ hp (e j)
    have hgd (j : Fin (n + 1)) : d j ≤ P.ord (g j) := by
      by_cases hj0 : j = 0
      · subst j
        rw [hg0]
        exact (hd (Fin.zero_le p)).trans (hord p)
      by_cases hjp : j = p
      · subst j
        simpa [g, e, Equiv.swap_apply_def, hj0] using (hord p).trans (hp 0)
      · simpa [g, e, Equiv.swap_apply_def, hj0, hjp] using hord j
    -- Subtract the residue multiples of the pivot from the tail only.
    let c : Fin (n + 1) → k := Fin.cons 0 (fun j ↦ -P.res (g j.succ / g 0))
    have hc : c 0 = 0 := by simp [c]
    let b := g + (c · • g 0)
    let t := Fin.tail b
    have hb : LinearIndependent k b := (linearIndependent_add_smul_iff hc).2 hg
    have hbspan : Submodule.span k (Set.range b) = Submodule.span k (Set.range g) :=
      span_range_add_pivot g c 0 hc
    have hb0 : b 0 = g 0 := by simp [b, hc]
    have ⟨ht, hnot⟩ := linearIndependent_finSucc.mp hb
    rw [hb0] at hnot
    have hv := hg.ne_zero 0
    let d' : Fin n → ℤ := fun j ↦ max (P.ord (g 0) + 1) (d j.succ)
    have hd' : Monotone d' := fun _ _ hij ↦
      max_le_max le_rfl (hd (Fin.strictMono_succ.monotone hij))
    have htd (j : Fin n) : d' j ≤ P.ord (t j) := by
      have htj : t j = (g j.succ / g 0 - algebraMap k F (P.res (g j.succ / g 0))) * g 0 := by
        change g j.succ + c j.succ • g 0 = _
        rw [sub_mul, div_mul_cancel₀ _ hv, sub_eq_add_neg]
        simp [c, Algebra.smul_def]
      have hq : g j.succ / g 0 - algebraMap k F (P.res (g j.succ / g 0)) ≠ 0 := by
        intro h
        have hzero : t j = 0 := by rw [htj, h, zero_mul]
        exact ht.ne_zero j hzero
      have ⟨hlt, hle⟩ := ord_residue_elimination P hres hv (hg.ne_zero j.succ) (hmin _) hq
      rw [← htj] at hlt hle
      exact max_le (by omega) ((hgd j.succ).trans hle)
    obtain ⟨y, hy, hspan, hmono, hyord⟩ := ih t ht d' hd' htd
    refine ⟨Fin.cons (g 0) y, hy.finCons (hspan.symm ▸ hnot), ?_, ?_, ?_⟩
    · calc
        Submodule.span k (Set.range (Fin.cons (g 0) y)) = Submodule.span k (Set.range b) := by
          rw [Fin.range_cons, Fin.range_fin_succ b, hb0, Submodule.span_insert,
            Submodule.span_insert, hspan]
        _ = Submodule.span k (Set.range f) := by rw [hbspan, hgrange]
    · change StrictMono (P.ord ∘ Fin.cons (g 0) y)
      rw [Fin.comp_cons, Fin.strictMono_cons]
      refine ⟨fun j ↦ ?_, hmono⟩
      have hj := (le_max_left (P.ord (g 0) + 1) (d j.succ)).trans (hyord j)
      change P.ord (g 0) < P.ord (y j)
      omega
    · rw [Fin.forall_iff_succ]
      refine ⟨?_, fun j ↦ ?_⟩
      · simpa only [Fin.cons_zero] using hgd 0
      · simpa only [Fin.cons_succ] using
          (le_max_right (P.ord (g 0) + 1) (d j.succ)).trans (hyord j)

end AbcDConjecture.Extended.Granville
