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
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Order.Filter.FilterProduct

/-!
# The rational logarithmic Jacobian bound

A sequence of evaluations in `ℚ` gives an embedding of a purely transcendental field into
an ultraproduct. At each rational place, choose one of a finite family of logarithmic charts.
The bound compares the logarithmic sizes of their Jacobians with the truncated nonunit charges
on a height scale tending to infinity.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Boundary

open AbcDConjecture.Transcendence.Arith Filter
open NumberField (absLogHeight₁)

/-- Charge `log p` once when some coordinate is not a unit at `p`, and zero at infinity. -/
def charge {I : Type} (v : Place ℚ) (y : I → ℚ) : ℝ := by
  classical
  exact match v with
  | .inf _ => 0
  | .fin v => if ∀ i, v.abv (y i) = 1 then 0 else Real.log (v.resPrime.val : ℝ)

/-- The Jacobian cost less the truncated charges is `o(H)` from above, uniformly in the chart
selection. -/
def RationalLogJacobianBound : Prop :=
  ∀ (S : Type) (u : Ultrafilter S) (H : S → ℝ), Tendsto H (u : Filter S) atTop →
  ∀ (E : Type) [Field E] [Algebra ℚ E]
    (φ : E →+* Germ (u : Filter S) ℚ) (ev : E → S → ℚ),
    (∀ a, φ a = (ev a : Germ (u : Filter S) ℚ)) →
    (∀ a, ∃ C : ℝ, ∀ᶠ s in (u : Filter S), absLogHeight₁ (ev a s) ≤ C * H s) →
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → E),
    AlgebraicIndependent ℚ x →
    IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  ∀ (b : Module.Basis I E Ω[E⁄ℚ]) (A : Type) [Fintype A] [Nonempty A]
    (y : A → I → E) (j : A → E),
    (∀ a, j a = b.det (fun i => dlog ℚ (y a i))) →
    (∀ a, j a ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in (u : Filter S), ∀ c : Place ℚ → A,
      ∑ᶠ v : Place ℚ, (Real.log (v.abv (ev (j (c v)) s)) -
        charge v (fun i => ev (y (c v) i) s)) ≤ ε * H s

end AbcDConjecture.Vojta.Geometry.Boundary
