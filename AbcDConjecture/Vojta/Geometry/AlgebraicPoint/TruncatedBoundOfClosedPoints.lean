/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.Counting
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.Volume
import AbcDConjecture.Vojta.Comparison.WeilMachine
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.MinimalDescent
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.HeightAndCounting
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterComparison
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith

/-!
# Transfer of the truncated inequality to algebraic points

The proper closed exception is uniform over the choices of Weil heights for the log canonical and
big reference lines. Changing either height by a bounded function costs at most an additive
constant, with the reference-height contribution scaled by `ε`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)

namespace AbcDConjecture.Vojta.Geometry

attribute [local instance] FieldOfDefinition.num

private theorem near_fixed {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Spec (.of K)} [IsProper π] {L : Line X} {M : X.Modules}
    (pres : Comparison.Represents L M) {g : X → ℝ} (hg : IsWeil L g)
    {h : AlgPt π → ℝ} (hh : Weil M h) :
    ∃ C : ℝ, ∀ x : AlgPt π, FieldOfDefinition x → |h x - g (x.val (closedPoint _))| ≤ C := by
  obtain ⟨f, hf, B, hB⟩ := pres.isWeil_of_weil hh
  obtain ⟨C, hC⟩ := hf.unique centerSpec hg π
  refine ⟨B + C, fun x P => (abs_sub_le _ _ _).trans (add_le_add (hB x) ?_)⟩
  have hc := hC (⟨P.desc.val⟩ : pt X P.F)
  simpa only [AbcDConjecture.AlgebraicGeometry.Scheme.pt.support, Comparison.supp_desc] using hc

/-- The truncated height inequality for algebraic points of bounded relative degree, computed at
their minimal fields of definition. -/
public theorem truncatedBound_of_closedPoints (bound : ClosedPointTruncatedBound) :
    Vojta.TruncatedHeightInequality := by
  intro K _ _ X π _ _ _ D hD A hline hbig M r hr ε hε
  obtain ⟨L, pres⟩ := Comparison.isLine_iff_exists_representation.mp hline
  have hL : Big L := (pres.big_iff π).mp hbig
  have hK := Comparison.represents_logCanonicalBundle π hD
  obtain ⟨g, hg⟩ := exists_isWeil π (logCanonical π D.support)
  obtain ⟨a, ha⟩ := exists_isWeil π L
  obtain ⟨Z, hz, hZ, hs, C, hC⟩ := bound π D.support (hD.nc π) M L hL g a hg ha r hr ε hε
  refine ⟨Z, hz, hZ, hs, fun h₁ h₂ w₁ w₂ => ?_⟩
  obtain ⟨B₁, hb₁⟩ := near_fixed hK hg w₁
  obtain ⟨B₂, hb₂⟩ := near_fixed pres ha w₂
  refine ⟨C + B₁ + ε * B₂, fun x P hx hrank => ?_⟩
  let p : pt X P.F := ⟨P.desc.val⟩
  have : Mono p.hom := P.mono_desc
  have he : p.support = x.val (closedPoint _) := Comparison.supp_desc x P
  have hd : Module.finrank ℚ P.F ≤ r * Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K P.F, mul_comm]
    exact Nat.mul_le_mul_right _ hrank
  have hh := hC p (by rwa [he]) hd
  have hcount : countingValue M D.support p = count M D.support P.desc := countingValue_eq ..
  rw [he, hcount] at hh
  linarith only [hh, (abs_le.mp (hb₁ x P)).2,
    mul_le_mul_of_nonneg_left (abs_le.mp (hb₂ x P)).1 hε.le]

end AbcDConjecture.Vojta.Geometry
