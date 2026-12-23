/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.An.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Weil heights via models

A proper model of a line bundle gives finite-place orders in frames at reductions. At infinity,
conjugation-compatible continuous Hermitian metrics give norms in the analytic topology. Their
weighted sum gives the model height.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

/-- A proper model carrying a line bundle inducing `L`. -/
structure LineModel (π : X ⟶ Sp K) (L : Line X) where
  Y : Scheme.{0}
  base : Y ⟶ Sp (𝓞 K)
  proper : IsProper base
  j : X ⟶ Y
  pb : IsPullback j π base (Sp.map (algebraMap (𝓞 K) K))
  line : Line Y
  iso : (Raw X)ˣ
  regular : (L / Hom.lineMap j line).Reg (iso : Raw X)

attribute [instance] LineModel.proper

/-- A continuous Hermitian metric, given by the norm of the chosen fiber basis.
A vector of coordinate `a` at `x` has norm `scale x * ‖a‖`. -/
structure HermitianMetric (L : Line X) where
  scale : pt X ℂ → ℝ
  pos : ∀ x, 0 < scale x
  conj : ∀ x : pt X ℂ, scale (x.map (starRingEnd ℂ)) = scale x
  continuous {x : pt X ℂ} {s : Raw X}
    (hs : L.RegAt x.support s) (hn : IsUnit (s x.support)) :
    ContinuousAt (fun y : pt X ℂ => scale y * ‖y.eval s‖) x

variable {π : X ⟶ Sp K} {L : Line X} {F : Type} [Field F] [NumberField F]

/-- Order of a nonzero vector at a finite place: extend the point across the valuation
ring and use a local frame about the image of the closed point. -/
def LineModel.HasOrder (m : LineModel π L) (x : pt X F) (w : FinPlace F)
    (a : F) (n : ℤ) : Prop :=
  ∃ y : pt m.Y (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = Hom.pt m.j x ∧
    ∃ s : Raw m.Y, m.line.RegAt y.support s ∧ IsUnit (s y.support) ∧
      w.valuation F (a / (x.eval m.iso * (Hom.pt m.j x).eval s)) = WithZero.exp (-n)

/-- The order in the model lattice at a finite place. -/
def LineModel.ord (m : LineModel π L) (x : pt X F) (w : FinPlace F) (a : F) : ℤ :=
  Classical.epsilon (m.HasOrder x w a)

/-- The exact height formula, evaluated at a nonzero vector `a` in the `F`-fiber. -/
def cvHeight (m : LineModel π L) (h : HermitianMetric L) (x : pt X F) (a : F) : ℝ :=
  ((∑ᶠ w : FinPlace F, Real.log w.asIdeal.absNorm * m.ord x w a) -
    (∑ w : InfinitePlace F,
      w.mult * Real.log (h.scale (x.map w.embedding) * ‖w.embedding a‖))) /
    Module.finrank ℚ F

end AbcDConjecture.Vojta.Geometry
