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
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Numerical.FramedDegree
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Presentations of degree by zero counts

A nonzero section gives a degree witness using the trivial denominator. On an integral
projective scheme, twisting by a high power of a very ample line gives a witness for every
line bundle. Neither result uses dimension one or Serre vanishing.
-/

public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.Transcendence (LineBundle)
open Bridge (sheaf)

variable {X : Scheme.{0}} [IsIntegral X]

/-- A nonzero regular section gives a degree presentation with trivial denominator. -/
theorem isDegree_zeros {L : Line X} {s : Raw X} (hs : L.Reg s) (hne : s ≠ 0) :
    Vojta.IsDegree (sheaf L) (zeros s) := by
  apply (isDegree_iff_framed _ _).mpr
  refine ⟨1, s, 1, by rwa [mul_one], hne, fun x => LineBundle.regAt_one _ x, ?_, ?_⟩
  · intro e
    let x : X := Classical.ofNonempty
    exact one_ne_zero (congrFun e x)
  · rw [zeros_one, Nat.cast_zero, sub_zero]

/-- The chosen degree has a presentation as a difference of zero counts. -/
theorem degree_spec {k : Type} [Field k] (π : X ⟶ Sp k) [IsProjective π] (L : Line X) :
    Vojta.IsDegree (sheaf L) (Vojta.degree (sheaf L)) := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have := IsProjective.isProper π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨n, hn⟩ := (ha.isAmple.eventually_globallyGenerated_mul L).exists
  obtain ⟨s, hs, x, hx⟩ := hn.eff
  obtain ⟨t, ht, y, hy⟩ := ha.globallyGenerated.eff.pow n
  apply Classical.epsilon_spec
  exact ⟨_, (isDegree_iff_framed _ _).mpr ⟨A ^ n, s, t, by rwa [mul_comm],
    fun e => hx.ne_zero (congrFun e x), ht, fun e => hy.ne_zero (congrFun e y), rfl⟩⟩

end AbcDConjecture.Vojta.Geometry.Numerical
