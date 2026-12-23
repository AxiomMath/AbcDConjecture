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
public import Mathlib.Algebra.FiniteSupport.Defs
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Comparison.Reduction
import AbcDConjecture.Vojta.Statements
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite support of truncated counts

The support of the local counting function consists exactly of the finite places with boundary
contact. For a point off a closed boundary, only finitely many such places occur.
-/

public section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.CountingModel

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {X : Scheme.{0}} {π : X ⟶ Spec (.of K)}

/-- The places contributing to the count are exactly the finite places with contact. -/
theorem support_localCount (M : CountingModel π) (D : Set X) (x : Pt π F) :
    Function.support (M.localCount D x) = Place.fin '' {w | Hit M D x w} := by
  classical
  ext v
  cases v with
  | inf w => simp [localCount, Function.mem_support]
  | fin w =>
    have hw : Real.log w.step ≠ 0 := (Real.log_pos w.one_lt_step).ne'
    simp [localCount, Function.mem_support, hw]

/-- Away from the boundary, the truncated count has only finitely many nonzero local terms. -/
theorem finite_localCount (M : CountingModel π) (D : Set X) (hD : IsClosed D) (x : Pt π F)
    (hx : x.val (IsLocalRing.closedPoint F) ∉ D) :
    Function.HasFiniteSupport (M.localCount D x) := by
  rw [Function.HasFiniteSupport, M.support_localCount]
  exact (Comparison.finite_contact M x D hD hx).image Place.fin

end AbcDConjecture.Vojta.CountingModel
