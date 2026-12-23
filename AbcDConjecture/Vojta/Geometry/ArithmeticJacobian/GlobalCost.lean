/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
public import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Core
public import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Density
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.Value
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith.Frontend

/-!
# Global cost computation

Given selectors of charts violating the arithmetic inequality, each conjugate copy of the
function field has a cost on spots with negative integral. The cost subtracts the log absolute
value of the Jacobian from the ramification and nonunit charges, with the charges truncated by
the absolute log of the marker.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

open Filter Module Function AbcDConjecture.Transcendence.Arith

section Stage

variable {K I A : Type} [Field K] [NumberField K]

/-- The ramification and nonunit charge capped by the absolute log of the marker. -/
@[expose] public def price (v : Place K) (r : ℕ) (x : I → K) : ℝ :=
  min (ram v + penalty v x) |Real.log (v.abv r)|

/-- The truncated charge is nonnegative. -/
public lemma price_nonneg (v : Place K) (r : ℕ) (x : I → K) : 0 ≤ price v r x :=
  le_min (add_nonneg (ram_nonneg _) (penalty_nonneg _ _)) (abs_nonneg _)

private lemma price_support (r : ℕ) (x : Place K → I → K) :
    HasFiniteSupport (fun v => price v r (x v)) :=
  eventually_cofinite.mp <| (Place.eventually_log (r : K)).mono fun v hv =>
    le_antisymm ((min_le_right _ _).trans_eq (by rw [hv, abs_zero])) (price_nonneg _ _ _)

/-- The weighted sum of logarithmic Jacobians less the nonunit penalties of the selected charts. -/
@[expose] public def income (f : A → I → K) (J : A → K) (sel : Place K → A) : ℝ :=
  ∑ᶠ v : Place K, v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))

private def cost (r : ℕ) (f : A → I → K) (J : A → K) (sel : Place K → A) (v : Place K) : ℝ :=
  price v r (f (sel v)) - Real.log (v.abv (J (sel v)))

private lemma cost_le [Finite A] [Finite I] {N : Type} [Field N] [NumberField N]
    (e : K →+* N) (r : ℕ) (f : A → I → K) (hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (sel : Place K → A) :
    (∑ᶠ v : Place N, v.weight * cost r f J sel (v.comap e)) + income f J sel ≤
      Real.log |NumberField.discr K| / finrank ℚ K := by
  have hs : HasFiniteSupport (cost r f J sel) :=
    (price_support r (fun v => f (sel v))).sub (finiteSupport_log J sel)
  have hc : HasFiniteSupport (fun v : Place K => v.weight * cost r f J sel v) :=
    hs.mul_right _
  have hi : HasFiniteSupport (fun v : Place K =>
      v.weight * (Real.log (v.abv (J (sel v))) - penalty v (f (sel v)))) :=
    ((finiteSupport_log J sel).sub (finiteSupport_penalty hf sel)).mul_right _
  rw [Place.weighted_comap e hs, income, ← finsum_add_distrib hc hi]
  refine le_trans ?_ ram_sum_le
  refine finsum_le_finsum (hc.add hi) (finiteSupport_ram.mul_right _) ?_
  intro v
  dsimp only
  rw [← mul_add, cost, sub_add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (min_le_left _ _)) v.weight_pos.le

end Stage

namespace Witness

open MeasureTheory Topology
open ArithmeticLimit (Controlled)

variable {ι K I A : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
  {u : Ultrafilter ι} {eval : K → ∀ i, F i} {H : ι → ℝ} {x : I → K}
  (W : Witness u eval H x)

/-- A coordinate index together with a place of its number field. -/
public abbrev Site := Σ i, Place (W.N i)

include W in
/-- A nonzero function specializes to nonzero values on a set in the ultrafilter. -/
public lemma eventual_eval_ne {y : K} (hy : y ≠ 0) :
    ∀ᶠ i in u, eval y i ≠ 0 := by
  have h : W.φ (W.θ 1 y) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr hy)
  rw [← W.rep_θ, Ultrafield.mk_ne_zero] at h
  exact h.mono fun _ hi => (map_ne_zero _).mp hi

variable [∀ i, NumberField (F i)]

/-- Restrict a site's place along the indicated embedding of the specialized field. -/
@[expose] public def base (g : W.G) (z : W.Site) : Place (F z.1) :=
  z.2.comap (W.emb g z.1)

/-- The absolute value at a site's restricted place is evaluation after the embedding. -/
public lemma abv_base (g : W.G) (z : W.Site) (y : F z.1) :
    (W.base g z).abv y = z.2.abv (W.emb g z.1 y) :=
  Place.abv_comap ..

variable {D : Type} (ℓ : ArithmeticLimit u H W.N W.φ)

/-- Limit of normalized prices for a fixed tuple. -/
@[expose] public def Pays (v : ℓ.V) (g : W.G) (y : D → K) (p : ℝ) : Prop :=
  Tendsto (fun z : W.Site =>
    price (W.base g z) (W.r z.1) (fun j => eval (y j) z.1) / ℓ.scl z)
    (ℓ.spot v) (𝓝 p)

variable (f : A → D → K) (J : A → K) (sel : ∀ i, Place (F i) → A)
  (g : W.G)

private def charge (z : W.Site) : ℝ :=
  cost (W.r z.1) (fun a j => eval (f a j) z.1)
    (fun a => eval (J a) z.1) (sel z.1) (W.base g z)

private lemma control [Finite A] : Controlled u ℓ.ρ (W.charge f J sel g) := by
  unfold charge cost
  apply Controlled.sub
  · apply (ℓ.ctrl W.marker).mono
    refine .of_forall fun i v => ?_
    rw [abs_of_nonneg (price_nonneg _ _ _)]
    refine (min_le_right _ _).trans_eq ?_
    rw [abv_base, map_natCast]
  · simp_rw [abv_base]
    exact Controlled.select (fun a => ℓ.ctrl (W.rep_θ g (J a)))
      (fun z => sel z.1 (W.base g z))

private lemma charge_lim [Finite A] (v : ℓ.V) {c : ℝ}
    (hc : Tendsto (fun z => W.charge f J sel g z / ℓ.scl z) (ℓ.spot v) (𝓝 c)) :
    ∃ a, W.Pays ℓ v g (f a) (c + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  have ha : ∃ a, ∀ᶠ z : W.Site in ℓ.spot v, sel z.1 (W.base g z) = a :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := ha
  refine ⟨a, (hc.add (ℓ.val_lim v (W.rep_θ g (J a)))).congr' ?_⟩
  filter_upwards [ha] with z hz
  rw [charge, cost, hz, abv_base, sub_div, sub_add_cancel]

variable [Finite A] [Finite D]

/-- Selectors with income exceeding the discriminant bound by a positive fraction of the
scale give a negative integral of the limiting cost in each conjugate. -/
public lemma negative (hf : ∀ a j, f a j ≠ 0)
    (h : Tendsto H u atTop) {ε : ℝ} (hε : 0 < ε)
    (bad : ∀ᶠ i in u, Real.log |NumberField.discr (F i)| / finrank ℚ (F i) + ε * H i <
      income (fun a j => eval (f a j) i) (fun a => eval (J a) i) (sel i)) :
    ∃ C, Integrable C ℓ.G.μ ∧ (∫ v, C v ∂ℓ.G.μ) < 0 ∧
      ∀ v, ∃ a, W.Pays ℓ v g (f a) (C v + Real.log (ℓ.G.abs v (W.θ g (J a)))) := by
  obtain ⟨C, hint, hspot, hglobal⟩ := ℓ.integral (W.control ℓ f J sel g)
  refine ⟨C, hint, ?_, fun v => W.charge_lim ℓ f J sel g v (hspot v)⟩
  have hne : ∀ᶠ i in u, ∀ a j, eval (f a j) i ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => W.eventual_eval_ne (hf a j)
  refine lt_of_le_of_lt ?_ (neg_lt_zero.mpr hε)
  apply le_of_tendsto hglobal
  filter_upwards [hne, bad, h.eventually (eventually_gt_atTop 0)] with i hi hb hpos
  rw [div_le_iff₀ hpos, neg_mul]
  have hcost := cost_le (W.emb g i) (W.r i) (fun a j => eval (f a j) i)
    hi (fun a => eval (J a) i) (sel i)
  exact (le_sub_iff_add_le.mpr hcost).trans <| by linarith only [hb]

end Witness

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
