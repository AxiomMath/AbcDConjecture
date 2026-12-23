/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Comparing simplex lattice counts

Subdivide each unit cube for the larger count at mesh `1/n`, then embed the
subcubes into those for the smaller count at mesh `1/m`. The ratio `m/n`
accounts for the cost of rounding the vertices.
-/

namespace AbcDConjecture.ABC.Decoder

open Finsupp

variable {ι X : Type*} [Fintype ι] {w : ι → ℝ} {f : X → ι →₀ ℕ} {a : ℝ}

private theorem subdivide
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    {m n : ℕ} [NeZero m] [NeZero n]
    (h : ∀ x, (weight w (f x) + ∑ i, w i) * n ≤ a * m) :
    Nonempty ((X × (ι → Fin n)) ↪ ({t : ι →₀ ℕ // weight w t ≤ a} × (ι → Fin m))) := by
  let e : (ℕ × Fin n) ≃ (ℕ × Fin m) :=
    (Nat.divModEquiv n).symm.trans (Nat.divModEquiv m)
  let g (p : X × (ι → Fin n)) : ι →₀ ℕ :=
    equivFunOnFinite.symm fun i => (e (f p.1 i, p.2 i)).1
  have hval (p : X × (ι → Fin n)) (i) :
      g p i * m ≤ (f p.1 i + 1) * n := by
    exact (Nat.div_mul_le_self (f p.1 i * n + (p.2 i).val) m).trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (p.2 i).isLt.le _)
  have hg (p : X × (ι → Fin n)) : weight w (g p) ≤ a := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (m : ℝ) by exact_mod_cast NeZero.pos m)
    refine le_trans ?_ (h p.1)
    rw [weight_eq_sum, weight_eq_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [nsmul_eq_mul, ← add_one_mul]
    rw [mul_right_comm, mul_right_comm _ (w i) (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval p i) (hw i)
  refine ⟨⟨fun p => (⟨g p, hg p⟩, fun i => (e (f p.1 i, p.2 i)).2), ?_⟩⟩
  intro p q hpq
  have hp (i) : (f p.1 i, p.2 i) = (f q.1 i, q.2 i) :=
    e.injective (Prod.ext
      (congrArg (fun t => t.1.val i) hpq)
      (congrArg (fun t => t.2 i) hpq))
  exact Prod.ext (hf (Finsupp.ext fun i => congrArg Prod.fst (hp i)))
    (funext fun i => congrArg Prod.snd (hp i))

open Filter in
/-- A weighted simplex count controls an injectively encoded set by a dilation factor
in each coordinate, provided its weights include the cost of rounding. -/
public theorem count_ratio [Fintype X] [Fintype {t : ι →₀ ℕ // weight w t ≤ a}]
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, weight w (f x) + ∑ i, w i ≤ a * C) :
    (Fintype.card X : ℝ) ≤ C ^ Fintype.card ι * Fintype.card {t : ι →₀ ℕ // weight w t ≤ a} := by
  classical
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((((tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop).pow _).mul_const _)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let m := ⌈C * (n : ℝ)⌉₊
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(Nat.ceil_pos.mpr (by positivity)).ne'⟩
  obtain ⟨e⟩ := subdivide hw hf (a := a) (m := m) (n := n) fun x =>
    (mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha)
  simp only [Function.comp_apply]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m : ℝ) ^ _)]
  norm_cast
  simpa using Fintype.card_le_of_embedding e

end AbcDConjecture.ABC.Decoder
