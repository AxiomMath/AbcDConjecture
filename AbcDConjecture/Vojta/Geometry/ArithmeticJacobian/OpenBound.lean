/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.Sober

/-!
# Truncated height bounds on an open set

The open form bounds all number-field-valued points on an open neighborhood of the generic
point disjoint from the boundary. Its complement gives a proper closed exceptional set for
the relative degree bound on closed points.
-/

public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (pt)

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Spec (.of k)}

/-- The truncated height bound on an open set containing the generic point, with an absolute
field-degree bound. The inequality applies to all field-valued points on the open set. -/
@[expose] def Bound (M : Vojta.CountingModel π) (D : Set X) (hL hA : X → ℝ)
    (r : ℕ) (ε : ℝ) : Prop :=
  ∃ U : X.Opens, genericPoint X ∈ U ∧ (U : Set X) ⊆ Dᶜ ∧
    ∃ c : ℝ, ∀ {E : Type} [Field E] [NumberField E] (y : pt X E),
      y.support ∈ U → Module.finrank ℚ E ≤ r →
      hL y.support ≤ Vojta.normalizedLogDiscriminant E + countingValue M D y + ε * hA y.support + c

/-- The complement of the open bound gives a closed exceptional set for points of bounded
relative degree. -/
theorem Bound.closedExceptional {M : Vojta.CountingModel π} {D : Set X} {hL hA : X → ℝ}
    {r : ℕ} {ε : ℝ} (h : Bound M D hL hA (r * Module.finrank ℚ k) ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ D ⊆ Z ∧
      ∃ c : ℝ, ∀ {E : Type} [Field E] [NumberField E] (x : pt X E) [Mono x.hom],
        x.support ∉ Z → Module.finrank ℚ E ≤ r * Module.finrank ℚ k →
        hL x.support ≤
          Vojta.normalizedLogDiscriminant E + countingValue M D x + ε * hA x.support + c := by
  obtain ⟨U, hU, hD, c, ineq⟩ := h
  refine ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl, ?_, fun _ hx hu => hD hu hx, c, ?_⟩
  · intro hZ
    exact (show genericPoint X ∉ (U : Set X)ᶜ from fun hz => hz hU) (hZ ▸ Set.mem_univ _)
  · intro E _ _ x _ hx hd
    exact ineq x (not_not.mp hx) hd

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge
