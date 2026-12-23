/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.ChartMachine
public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
import AbcDConjecture.Vojta.Comparison.Frames
import AbcDConjecture.Vojta.Comparison.Counting
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Geometry.Height.Formula
import AbcDConjecture.Vojta.Geometry.Height.Center
import Mathlib.Analysis.Normed.Group.Basic

/-! # Weil heights from the chosen sheaf model

The exact model formula defines a genuine framed Weil height on the scheme, for *any*
choice of stalk coordinates and Hermitian metric. Arbitrary Weil heights on algebraic points
need not be equal on points of the same support, so the comparison to a height on the scheme
is up to a uniformly bounded function, not an asserted factorization through the support.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {k : Type} [Field k] [NumberField k]
variable {π : X ⟶ Spec (.of k)} [IsProper π] {M : X.Modules} {L : Line X}

attribute [local instance] FieldOfDefinition.num

/-- Every chosen model and metric computes one Weil height of the *given* framed line,
uniformly over finite fields of values and every nonzero vector. -/
public theorem Represents.exactHeight (r : Represents L M) (m : Model π M) (b : StalkCoordinates M)
    (H : Hermitian π b) : ∃ g : X → ℝ, Geometry.IsWeil L g ∧
      ∀ {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) (a : F),
        a ≠ 0 → formula m b H x a = g (x.val (closedPoint F)) := by
  obtain ⟨L', e, rfl⟩ := r.present_coords b
  obtain ⟨c⟩ := chart m e
  obtain ⟨g, hg, eq⟩ := c.rep.exactHeight Geometry.centerSpec (metric e H)
  refine ⟨g, hg.iso ((show Represents L' M from ⟨e⟩).isomorphic r), fun x a ha => ?_⟩
  exact (c.formula_eq_cvHeight H x a ha).trans (eq ⟨x.val⟩ a ha)

/-- An arbitrary Weil height on algebraic points is uniformly close to an actual height on
the supports, with `IsWeil` proved for that height. -/
public theorem Represents.isWeil_of_weil (r : Represents L M) {f : AlgPt π → ℝ} (hf : Weil M f) :
    ∃ g : X → ℝ, Geometry.IsWeil L g ∧ ∃ C : ℝ, ∀ x : AlgPt π,
      |f x - g (x.val (closedPoint (AlgebraicClosure k)))| ≤ C := by
  obtain ⟨m, b, H, C, hC⟩ := hf
  obtain ⟨g, hg, eq⟩ := r.exactHeight m b H
  refine ⟨g, hg, C, fun x => ?_⟩
  let P := Geometry.Point.fieldOfDefinition x
  have he := eq P.desc 1 one_ne_zero
  rw [supp_desc x P] at he
  exact he ▸ hC x P

/-- A height boundedly close to a framed Weil height on scheme points satisfies the actual
sheaf-model formula whenever the line has a model. -/
public theorem Represents.weil_of_isWeil (r : Represents L M) (m : Model π M)
    {g : X → ℝ} (hg : Geometry.IsWeil L g) {f : AlgPt π → ℝ}
    (C : ℝ) (hC : ∀ x, |f x - g (x.val (closedPoint (AlgebraicClosure k)))| ≤ C) : Weil M f := by
  obtain ⟨e⟩ := r
  obtain ⟨H⟩ := exists_metric (π := π) (show Represents L M from ⟨e⟩).line (coord e)
  obtain ⟨t, ht, eq⟩ := (show Represents L M from ⟨e⟩).exactHeight m (coord e) H
  obtain ⟨B, hB⟩ := hg.unique Geometry.centerSpec ht π
  refine ⟨m, coord e, H, C + B, fun x P => ?_⟩
  rw [eq P.desc 1 one_ne_zero, supp_desc]
  refine (abs_sub_le (f x) _ _).trans (add_le_add (hC x) ?_)
  have hz := hB (⟨P.desc.val⟩ : pt X P.F)
  simpa only [AbcDConjecture.AlgebraicGeometry.Scheme.pt.support, supp_desc] using hz

end AbcDConjecture.Vojta.Comparison
