/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import Mathlib.Data.Set.Card

/-! # The smallest four-term exception

A normalized plane equation encodes an irreducible curve meeting the boundary complement `U`.
The numerical tests use the genus of its function field and the number of distinct places over
the coordinate hyperplanes. Both tests include equality.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight)

/-- Genus of the normalization. -/
def Curve.g (s : Curve) : ℕ := genus qbar s.Fn

/-- Number of distinct geometric points of the normalization over the boundary. -/
def Curve.r (s : Curve) : ℕ := (marks qbar s.f).ncard

/-- Numerical test for the curve to belong to the exceptional locus at `c`. -/
def Box (c : ℝ) (s : Curve) : Prop :=
  s.g = 0 ∧ (s.m : ℝ) ≥ c * ((s.r : ℝ) - 2) ∨
  s.g = 1 ∧ (s.m : ℝ) ≥ c * (s.r : ℝ)

/-- Normalized equations passing the test. -/
def bad (c : ℝ) : Set Poly :=
  {p | ∃ s : Curve, Box c s ∧ s.poly = p}

/-- Union of the exceptional curves inside the boundary complement. -/
def exceptional (c : ℝ) : Set (Fin 2 → qbar) :=
  ⋃ p ∈ bad c, locus p

/-- Product of the normalized exceptional equations. -/
def equation (c : ℝ) : Poly := ∏ᶠ p ∈ bad c, p

/-- A relatively Zariski-closed subset of the boundary complement. -/
def Closed (Z : Set (Fin 2 → qbar)) : Prop :=
  ∃ ps : Set Poly, Z = {x | U x ∧ ∀ p ∈ ps, MvPolynomial.eval x p = 0}

/-- The uniform height estimate on `S ∩ U`. -/
def Estimate (c : ℝ) (S : Set (Fin 2 → qbar)) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, ∀ (E : IntermediateField ℚ qbar) [NumberField E] (x : Fin 2 → qbar),
    U x → x ∈ S → (∀ i, coords x i ∈ E) →
      projectiveHeight (coords x) ≤ c * rad E (coords x) + C * cost u E

/-- Unbounded excess over a single number field on every nonempty basic open of the curve. -/
def Forced (c : ℝ) (s : Curve) : Prop :=
  ∃ (E : IntermediateField ℚ qbar) (_hE : NumberField E),
    ∀ (M : ℝ) (p : Poly), (locus s.poly \ locus p).Nonempty →
      ∃ x ∈ locus s.poly \ locus p, (∀ i, coords x i ∈ E) ∧
        c * rad E (coords x) + M < projectiveHeight (coords x)

/-- The smallest closed exception assertion at coefficient `c`. -/
structure Smallest (c : ℝ) : Prop where
  /-- Only finitely many curves pass the numerical test. -/
  finite : (bad c).Finite
  /-- Their product is nonzero. -/
  nonzero : equation c ≠ 0
  /-- The single product equation cuts out their union. -/
  union_eq : exceptional c = locus (equation c)
  /-- The product equation descends to `ℚ`. -/
  rational : ∃ q : MvPolynomial (Fin 2) ℚ,
    MvPolynomial.map (algebraMap ℚ qbar) q = equation c
  closed : Closed (exceptional c)
  proper : ∃ x, U x ∧ x ∉ exceptional c
  /-- Every nonempty basic open of the exceptional locus is infinite. -/
  no_isolated : ∀ p : Poly, (exceptional c \ locus p).Nonempty →
    (exceptional c \ locus p).Infinite
  /-- The height estimate holds outside the exceptional locus. -/
  upper : Estimate c (exceptional c)ᶜ
  /-- Every closed exception contains this one. -/
  minimal : ∀ Z, Closed Z → Estimate c Zᶜ → exceptional c ⊆ Z
  /-- On a curve failing the test the height estimate holds. -/
  good : ∀ s : Curve, ¬ Box c s → Estimate c (locus s.poly)
  /-- On a curve passing the test the height excess is unbounded. -/
  forced : ∀ s : Curve, Box c s → Forced c s

end AbcDConjecture.Vojta.Unbounded.Four
