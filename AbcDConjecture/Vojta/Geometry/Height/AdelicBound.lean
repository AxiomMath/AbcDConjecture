/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Product
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Data.Finsupp.Order

/-!
# Adelic bounds on local height errors

An adelic bound records one real number at each rational place, with finite support. Domination
of a difference of local prices by such a bound implies a uniform bound for the difference
of their global weighted sums, independent of the field of definition.
-/

@[expose] public section

open Filter AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Geometry

/-- A finitely supported log-scale bound on the rational places, with `none` for infinity. -/
abbrev PlaceBound := Option Nat.Primes →₀ ℝ

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

/-- The absolute differences of two families of prices are bounded along the ultrafilter
by one adelic bound, evaluated at the underlying rational places. -/
def AdNear (u : Ultrafilter ι) (v : ∀ i, Place (F i)) (p q : ι → ℝ) : Prop :=
  ∃ C : PlaceBound, ∀ᶠ i in u, |p i - q i| ≤ C (v i).base

variable {u : Ultrafilter ι} {v : ∀ i, Place (F i)} {p q r s : ι → ℝ}

namespace AdNear

theorem of_eventuallyEq (h : p =ᶠ[u] q) : AdNear u v p q :=
  ⟨0, h.mono fun i hi => by simp [hi]⟩

@[refl] theorem refl (p : ι → ℝ) : AdNear u v p p := of_eventuallyEq .rfl

@[symm] theorem symm (h : AdNear u v p q) : AdNear u v q p :=
  let ⟨C, hC⟩ := h
  ⟨C, hC.mono fun _ hi => (abs_sub_comm ..).trans_le hi⟩

theorem trans (h : AdNear u v p q) (k : AdNear u v q r) : AdNear u v p r := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨D, hd⟩ := k
  refine ⟨C + D, ?_⟩
  filter_upwards [hc, hd] with i hi hj
  exact (abs_sub_le ..).trans (add_le_add hi hj)

theorem add (h : AdNear u v p q) (k : AdNear u v r s) :
    AdNear u v (fun i => p i + r i) (fun i => q i + s i) := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨D, hd⟩ := k
  refine ⟨C + D, ?_⟩
  filter_upwards [hc, hd] with i hi hj
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hi hj)

theorem neg (h : AdNear u v p q) : AdNear u v (fun i => -p i) (fun i => -q i) := by
  obtain ⟨C, hc⟩ := h.symm
  exact ⟨C, hc.mono fun _ hi => by rwa [neg_sub_neg]⟩

end AdNear

/-- An adelic bound for a local difference bounds the difference of the global weighted sums. -/
theorem PlaceBound.weighted_sub_le (C : PlaceBound) {K : Type} [Field K] [NumberField K]
    {f g : Place K → ℝ} (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (h : ∀ v, f v - g v ≤ C v.base) :
    (∑ᶠ v : Place K, v.weight * f v) - (∑ᶠ v : Place K, v.weight * g v) ≤ ∑ᶠ b, C b := by
  have hf' : Function.HasFiniteSupport (fun v : Place K => v.weight * f v) :=
    hf.mul_right Place.weight
  have hg' : Function.HasFiniteSupport (fun v : Place K => v.weight * g v) :=
    hg.mul_right Place.weight
  rw [← finsum_sub_distrib hf' hg', ← Place.weighted_base K C.hasFiniteSupport]
  refine finsum_le_finsum (hf'.sub hg')
    ((Place.hasFiniteSupport_base C.hasFiniteSupport).mul_right Place.weight) (fun v => ?_)
  simpa only [Pi.sub_apply, Pi.mul_apply, ← mul_sub] using
    mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

end AbcDConjecture.Vojta.Geometry
