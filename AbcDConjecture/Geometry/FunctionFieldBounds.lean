/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Geometry.LogDet.CurveLog
import AbcDConjecture.Geometry.LogDet.CurveRefined
import AbcDConjecture.Geometry.LogDet.RelationRank
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import Mathlib.Data.Fintype.Card

/-! # The full-span function-field inequalities -/

public section

open scoped BigOperators

namespace AbcDConjecture

open Vojta.Unbounded.Four

/-- §3, “Function field inequality”.
Brownawell–Masser bounds for a full-span projective tuple, including the refined count of
coordinate zeros. Both degree and the right-hand sides are compared in `ℤ`. -/
theorem functionFieldBounds (k F : Type*) [Field k] [CharZero k]
    [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] (n : ℕ) (hn : 2 ≤ n)
    (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0) (hsum : ∑ i, x i = 0)
    (hrank : Module.finrank k (Submodule.span k (Set.range x)) = n) :
    let m := deg (lineDiv k x)
    let r := (marks k x).ncard
    let g := genus k F
    let z := fun j ↦ Set.ncard {P : Place k F | ∃ i, P.ord (x i) < P.ord (x j)}
    m ≤ (n.choose 2 : ℤ) * (2 * g - 2 + r) ∧
      m ≤ (n - 1 : ℤ) * ((n : ℤ) * (g - 1 : ℤ) + ∑ j, (z j : ℤ)) := by
  have hspan : Module.finrank k (Submodule.span k (Set.range x)) =
      Fintype.card (Fin (n + 1)) - 1 := by
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hrank
  have hsub : NoVanishingSubsum Finset.univ x :=
    ((LogDet.relation_rank k x).2 ⟨0⟩ hsum hspan).2
  dsimp only
  constructor
  · simpa only [hrank] using LogDet.curve_logarithmic_bound (k := k) x hx hsum hsub
  · exact LogDet.curve_individual_bound n hn x hx hsum hrank

end AbcDConjecture
