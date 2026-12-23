/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import AbcDConjecture.Vojta.Geometry.Birational.Resolution
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionTransport
import AbcDConjecture.Vojta.Geometry.Exceptional.ResolutionIndependence
import AbcDConjecture.Vojta.Geometry.Logarithmic.Discrepancy
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.FieldTheory.Perfect

/-! # Rational effectivity on different resolutions

Pulling back to a common log resolution preserves rational effectivity of a power of the
log canonical line divided by a power of the reference line. The two comparisons use the
same reduced boundary and the same pulled-back reference line on the common resolution.
-/

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap comp_lineMap)

namespace AbcDConjecture.Vojta.Geometry.Numerical

/-- For any two resolutions, the same rational differences of the framed log canonical line and the
pulled-back reference line are rationally effective. -/
public theorem qEff_resolution_iff_resolution {k : Type} [Field k] [CharZero k]
    {X V W : Scheme.{0}} {π : X ⟶ Spec (.of k)} [IsSeparated π] {D : Set X} (hD : IsClosed D)
    {f : V ⟶ X} {g : W ⟶ X} (hf : Resolution π D f) (hg : Resolution π D g)
    (H : Line X) (a b : ℕ) :
    QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ b / (lineMap f H) ^ a) ↔
      QEff (logCanonical (g ≫ π) (g ⁻¹' D) ^ b / (lineMap g H) ^ a) := by
  have hf' := (Comparison.resolution_iff hD).mp hf
  have hg' := (Comparison.resolution_iff hD).mp hg
  obtain ⟨Z, p, q, hp, hq, e⟩ := hf'.common hg'
  have := hf'.integral
  have := hg'.integral
  have := hf'.proper_comp
  have := hg'.proper_comp
  have := hf'.snc.smooth
  have := hg'.snc.smooth
  have h₁ := canonicalSpec.qEff_resolves_iff hf'.snc.nc hp b (lineMap f (H ^ a))
  have h₂ := canonicalSpec.qEff_resolves_iff hg'.snc.nc hq b (lineMap g (H ^ a))
  have hH : lineMap p (lineMap f (H ^ a)) = lineMap q (lineMap g (H ^ a)) := by
    simpa only [comp_lineMap, MonoidHom.comp_apply] using
      congrArg (fun u : Z ⟶ X => lineMap u (H ^ a)) e
  have hK : logCanonical (p ≫ f ≫ π) (p ⁻¹' f ⁻¹' D) =
      logCanonical (q ≫ g ≫ π) (q ⁻¹' g ⁻¹' D) := by
    change logCanonical (p ≫ f ≫ π) ((p ≫ f) ⁻¹' D) =
      logCanonical (q ≫ g ≫ π) ((q ≫ g) ⁻¹' D)
    rw [← Category.assoc, e, Category.assoc]
  rw [hK, hH] at h₁
  simpa only [map_pow] using h₁.symm.trans h₂

end AbcDConjecture.Vojta.Geometry.Numerical
