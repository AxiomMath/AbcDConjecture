/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import AbcDConjecture.Vojta.Geometry.Height.AdelicBound
import AbcDConjecture.Transcendence.Arith.Place.Value

/-!
# Comparing truncated counts at finitely many rational places

A local count above the prime `p` is at most `log p`. Consequently two counts that agree
off a fixed finite set of rational places differ by a bound independent of the value field.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.CountingModel

variable {K : Type} [Field K] [NumberField K] {F : Type} [Field F] [NumberField F] [a : Algebra K F]
variable {X Y : Scheme.{0}} {π : X ⟶ Spec (.of K)}

/-- A place over a rational prime contributes at most its log; there is no infinite contribution. -/
def cap : Option Nat.Primes → ℝ
  | none => 0
  | some p => Real.log p.val

/-- Ramification can only decrease the log step at the given prime. -/
theorem le_cap (M : CountingModel π) (D : Set X) (x : Pt π F) (v : Place F) :
    M.localCount D x v ≤ cap v.base := by
  classical
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    have e := le_self_pow₀ w.one_lt_step.le w.e_pos.ne'
    rw [w.step_pow_e] at e
    simp only [localCount, Place.base_fin, cap]
    split
    · exact Real.log_le_log w.step_pos e
    · exact Real.log_nonneg (w.one_lt_step.le.trans e)

/-- The error from changing the local tests at finitely many rational places is uniform over all
fields of values. The two points may induce different base-field structures on the same
field of values. -/
theorem count_sub_le {k : Type} [Field k] [NumberField k] [b : Algebra k F]
    {q : Y ⟶ Spec (.of k)} {M : CountingModel π} {N : CountingModel q}
    {D : Set X} {E : Set Y} {x : Pt π F} {y : Pt q F}
    (hx : Function.HasFiniteSupport (M.localCount D x))
    (hy : Function.HasFiniteSupport (N.localCount E y))
    {s : Set (Option Nat.Primes)} (hs : s.Finite)
    (h : ∀ v : Place F, v.base ∉ s → M.localCount D x v = N.localCount E y v) :
    count M D x - count N E y ≤ ∑ᶠ b, s.indicator cap b := by
  classical
  have hs' : (Function.support (s.indicator cap)).Finite :=
    hs.subset fun _ hb => by_contra fun hn => hb (Set.indicator_of_notMem hn _)
  rw [M.count_eq_mean, N.count_eq_mean]
  refine Geometry.PlaceBound.weighted_sub_le (Finsupp.ofSupportFinite _ hs') hx hy fun v => ?_
  rw [Finsupp.ofSupportFinite_coe]
  by_cases hv : v.base ∈ s
  · rw [Set.indicator_of_mem hv]
    exact (sub_le_self _ (N.localCount_nonneg E y v)).trans (M.le_cap D x v)
  · rw [Set.indicator_of_notMem hv, h v hv, sub_self]

end AbcDConjecture.Vojta.CountingModel
