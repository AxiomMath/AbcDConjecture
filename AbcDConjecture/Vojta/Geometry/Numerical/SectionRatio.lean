/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Numerical.ThresholdBounds
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
import all AbcDConjecture.Vojta.Geometry.Numerical.ThresholdBounds
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.CategoryTheory.Iso

/-!
# Section ratios and rational effectivity

On an integral scheme, a cleared-denominator Cartier witness is equivalent to rational
effectivity of the corresponding quotient of framed lines.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.Transcendence (LineBundle)

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Comparison

/-- A section ratio is exactly rational effectivity of the quotient in framed presentations. -/
public theorem sectionRatio_iff_qEff {X : Scheme.{0}} [IsIntegral X] {L H : Line X}
    {M N : X.Modules} (hL : Represents L M) (hH : Represents H N) {a b : ℕ} :
    SectionRatio M N a b ↔ QEff (L ^ b / H ^ a) := by
  have hprod (n : ℕ) :
      Represents (H ^ (n * a) * (L ^ b / H ^ a) ^ n) (tensorPow M (n * b)) := by
    rw [div_pow, ← pow_mul' L n b, ← pow_mul' H n a, mul_div_cancel]
    exact hL.pow (n * b)
  rw [SectionRatio]
  constructor
  · rintro ⟨n, hn, D, E, hD, hE, ⟨e⟩⟩
    obtain ⟨K, hK⟩ := isLine_iff_exists_representation.mp hE.1
    have h := (((hH.pow (n * a)).mul hK).trans e).isomorphic (hprod n)
    have hcancel := (LineBundle.Isomorphic.refl ((H ^ (n * a))⁻¹)).mul h
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at hcancel
    exact ⟨n, hn, (hK.eff_iff_cartier.mpr ⟨D, hD, hE⟩).of_isomorphic hcancel⟩
  · rintro ⟨n, hn, heff⟩
    have hQ := represents_sheaf ((L ^ b / H ^ a) ^ n)
    obtain ⟨D, hD, hE⟩ := hQ.eff_iff_cartier.mp heff
    obtain ⟨i⟩ := (hH.pow (n * a)).mul hQ
    obtain ⟨j⟩ := hprod n
    exact ⟨n, hn, D, _, hD, hE, ⟨i ≪≫ j.symm⟩⟩

end AbcDConjecture.Vojta.Geometry.Numerical
