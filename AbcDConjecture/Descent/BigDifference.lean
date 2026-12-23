/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Geometry.Numerical.PositiveFunctionals
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Statements
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Closure

/-! # Geometric bigness of a real difference of two lines -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry.Descent

/-- Bigness of a real difference, tested in the real numerical divisor space on the geometric
fibre. The interior is relative to this space of numerical classes. -/
@[expose] public def BigDifference {k : Type} [Field k]
    {V : Scheme.{0}} (π : V ⟶ Spec (.of k)) [AbcDConjecture.AlgebraicGeometry.IsProjective π]
    (L A : Line V) (c : ℝ) : Prop :=
  let p := pullback.fst π (Spec.algebraMap k (AlgebraicClosure k))
  Numerical.lineClass (lineMap p L) - c • Numerical.lineClass (lineMap p A) ∈
    interior {x : numericalSpace (pullback π (Spec.algebraMap k (AlgebraicClosure k))) |
      x.val ∈ pseudoeff _}

end AbcDConjecture.Vojta.Geometry.Descent
