/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.ABC.DiscriminantBound
import AbcDConjecture.Transcendence.Exponential.RR.SpanCost
import AbcDConjecture.ABC.LogRootDiscriminant
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Cost upon adjoining a fixed number field

Short integral `ℚ`-bases give a short integral spanning family for the compositum and bound its
root discriminant up to a polynomial factor in the absolute degree. In `bound_sup_cost`, adjoining
a fixed field is allowed with initial cost exponent `u / 2` in place of `u`. No linear disjointness
is assumed.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

open NumberField Module Real AbcDConjecture.ABC AbcDConjecture.Transcendence.Exponential.RR.K

private lemma bound_of_small_spanning {L : Type} [Field L] [NumberField L]
    {S : Set L} {A : ℝ} (hs : Submodule.span ℚ S = ⊤)
    (h : ∀ x ∈ S, IsIntegral ℤ x ∧ ∀ w : InfinitePlace L, w x ≤ exp A) :
    logRootDiscriminant L ≤ 2 * log (finrank ℚ L) + 2 * A := by
  let b := Basis.ofSpan hs.ge
  let c := b.reindex (b.indexEquiv (finBasis ℚ L))
  have hc i : c i ∈ S := by
    rw [show c i = _ from b.reindex_apply _ i]
    exact Basis.ofSpan_subset hs.ge (Set.mem_range_self _)
  exact logRootDiscriminant_le_of_basis c (fun i ↦ (h _ (hc i)).1) (fun i ↦ (h _ (hc i)).2)

private lemma exp_scale (L : Type) [Field L] [NumberField L] :
    exp (log 64 + logRootDiscriminant L) = 64 * rootDiscr L := by
  have hl : logRootDiscriminant L = log (rootDiscr L) := by
    rw [SpanCost.log_rootDiscr, logRootDiscriminant, log_abs]
  rw [hl, exp_add, exp_log (by norm_num),
    exp_log (zero_lt_one.trans_le (SpanCost.root_one_le L))]

variable {Ω : Type} [Field Ω] [CharZero Ω] (E k : IntermediateField ℚ Ω)

open scoped TensorProduct
open Algebra.TensorProduct IntermediateField

/-
Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Lutz
-/
private lemma basic_bound [NumberField E] [NumberField k] [NumberField ↥(E ⊔ k)] :
    logRootDiscriminant ↥(E ⊔ k) ≤
      2 * log (finrank ℚ ↥(E ⊔ k)) +
      2 * ((log 64 + logRootDiscriminant E) + (log 64 + logRootDiscriminant k)) := by
  obtain ⟨b, hb⟩ := SpanCost.small_basis E
  obtain ⟨c, hc⟩ := SpanCost.small_basis k
  let f := productMap E.val k.val
  have hf : f.range = (E ⊔ k).toSubalgebra := by
    rw [productMap_range, range_val, range_val, sup_toSubalgebra_of_left]
  let g : E ⊗[ℚ] k →ₐ[ℚ] ↥(E ⊔ k) :=
    f.codRestrict _ (fun x => hf ▸ Set.mem_range_self x)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ : x.val ∈ f.range := hf.symm ▸ x.property
    exact ⟨y, Subtype.ext hy⟩
  have hS : Submodule.span ℚ (g.toLinearMap '' Set.range (b.tensorProduct c)) = ⊤ := by
    rw [← Submodule.map_span, Basis.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact hg
  let iE := inclusion (show E ≤ E ⊔ k from le_sup_left)
  let ik := inclusion (show k ≤ E ⊔ k from le_sup_right)
  apply bound_of_small_spanning hS
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
  rw [Basis.tensorProduct_apply, show g.toLinearMap (b i ⊗ₜ[ℚ] c j) =
    iE (b i) * ik (c j) from Subtype.ext (productMap_apply_tmul ..)]
  constructor
  · exact ((hb i).1.map iE).mul ((hc j).1.map ik)
  intro w
  have hi : w (iE (b i)) ≤ exp (log 64 + logRootDiscriminant E) := by
    rw [exp_scale]
    exact (hb i).2 (w.comap iE.toRingHom)
  have hj : w (ik (c j)) ≤ exp (log 64 + logRootDiscriminant k) := by
    rw [exp_scale]
    exact (hc j).2 (w.comap ik.toRingHom)
  rw [map_mul, exp_add]
  exact mul_le_mul hi hj (w.val.nonneg _) (exp_pos _).le

private lemma scalar {d c δ v : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hv : 0 < v) :
    1 + 2 * (log d + δ + c) ≤
      (1 + 2 * (v⁻¹ + 1 + c)) * (d ^ v * (1 + δ)) := by
  have he : d ^ v ≤ d ^ v * (1 + δ) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hk := (one_le_rpow hd hv.le).trans he
  have ha : log d ≤ v⁻¹ * (d ^ v * (1 + δ)) := by
    apply (log_le_rpow_div (by positivity) hv).trans
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hb : δ ≤ d ^ v * (1 + δ) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow hd hv.le))
  have hc' : c ≤ c * (d ^ v * (1 + δ)) := le_mul_of_one_le_right hc hk
  linear_combination hk + 2 * ha + 2 * hb + 2 * hc'

/-- For fixed `k`, `cost (u / 2) (E ⊔ k)` is bounded by a constant times `cost u E`. -/
public theorem bound_sup_cost [NumberField k] {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ (E : IntermediateField ℚ Ω) [NumberField E] [NumberField ↥(E ⊔ k)],
      cost (u / 2) ↥(E ⊔ k) ≤ C * cost u E := by
  let v := u / 2
  let n : ℝ := finrank ℚ k
  let c := log n + logRootDiscriminant k + 2 * log 64
  have hv : 0 < v := half_pos hu
  have hn : 1 ≤ n := by unfold n; exact_mod_cast finrank_pos
  have hk : 0 ≤ logRootDiscriminant k := logRootDiscriminant_nonneg _
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨n ^ v * (1 + 2 * (v⁻¹ + 1 + c)), ?_⟩
  intro E _ _
  let d : ℝ := finrank ℚ E
  let D : ℝ := finrank ℚ ↥(E ⊔ k)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast finrank_pos
  have hD : 0 < D := by unfold D; exact_mod_cast finrank_pos
  have hr : D ≤ d * n := by unfold D d n; exact_mod_cast E.finrank_sup_le k
  have hl : log D ≤ log d + log n := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log hD hr
  have h : logRootDiscriminant ↥(E ⊔ k) ≤ 2 * (log d + logRootDiscriminant E + c) := by
    unfold c
    linear_combination basic_bound E k + 2 * hl
  have hs := (add_le_add_right h 1).trans (scalar hd hc (logRootDiscriminant_nonneg _) hv)
  calc
    cost (u / 2) ↥(E ⊔ k)
        ≤ (d * n) ^ v * ((1 + 2 * (v⁻¹ + 1 + c)) * (d ^ v * (1 + logRootDiscriminant E))) :=
          by
          rw [cost_eq_discr]
          exact mul_le_mul (rpow_le_rpow hD.le hr hv.le) hs
            (add_nonneg zero_le_one (logRootDiscriminant_nonneg _)) (by positivity)
    _ = _ := by
      rw [mul_rpow (by positivity) (by positivity), cost_eq_discr, logRootDiscriminant,
        show (finrank ℚ E : ℝ) = d from rfl, show u = v + v by unfold v; ring,
        rpow_add (by positivity)]
      ring

end AbcDConjecture.Vojta.Unbounded.Four
