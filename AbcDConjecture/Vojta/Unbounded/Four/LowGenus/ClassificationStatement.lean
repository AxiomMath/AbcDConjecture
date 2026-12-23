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
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Single
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Data for low-genus curve classification

The low-genus classification over the algebraic closure of `ℚ` is expressed as a hypothesis on
Weierstrass charts and their place data.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

open AbcDConjecture.Transcendence (qbar)
open scoped IntermediateField

variable {F : Type*} [Field F] [Algebra qbar F]

/-- Short Weierstrass coordinates for a chosen origin. -/
structure CubicChart (O : Place qbar F) where
  /-- Coefficient of the linear term. -/
  a : qbar
  /-- Constant coefficient. -/
  b : qbar
  /-- Nonvanishing of the discriminant expression. -/
  smooth : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0
  /-- First affine coordinate. -/
  x : F
  /-- Second affine coordinate. -/
  y : F
  /-- The affine Weierstrass equation. -/
  equation : y ^ 2 = x ^ 3 + algebraMap qbar F a * x + algebraMap qbar F b
  /-- The first coordinate has a double pole and no other poles. -/
  poles_x : poles x = Finsupp.single O 2
  /-- The second coordinate has a triple pole and no other poles. -/
  poles_y : poles y = Finsupp.single O 3

/-- Generation and place data for a short Weierstrass chart. -/
structure CubicData (O : Place qbar F) extends CubicChart O where
  /-- The affine coordinates generate the function field. -/
  generate : qbar⟮x, y⟯ = ⊤
  /-- Each affine point on the cubic lifts to a place away from the origin. -/
  lift (u v : qbar) (h : v ^ 2 = u ^ 3 + a * u + b) :
    ∃ P : Place qbar F, P ≠ O ∧ P.res x = u ∧ P.res y = v
  /-- The automorphism corresponding to taking the opposite point. -/
  σ : F ≃ₐ[qbar] F
  /-- Taking the opposite fixes the first coordinate. -/
  σx : σ x = x
  /-- Taking the opposite negates the second coordinate. -/
  σy : σ y = -y
  /-- Taking the opposite twice is the identity. -/
  σ_involutive : Function.Involutive σ
  /-- The fiber of the first coordinate counts a place and its opposite, with multiplicity. -/
  div_x (P P' : Place qbar F) (h : P ≠ O) (h' : ∀ z, P'.ord z = P.ord (σ z)) :
    divs (x - algebraMap qbar F (P.res x)) =
      Finsupp.single P 1 + Finsupp.single P' 1 - Finsupp.single O 2

/-- The low-genus classification over `qbar`. -/
class Classification : Prop where
  /-- At each place of a genus-zero curve there is a function with just a simple pole there. -/
  line {F : Type*} [Field F] [Algebra qbar F] [IsCurve qbar F]
    (h : genus qbar F = 0) (O : Place qbar F) :
    ∃ x : F, poles x = Finsupp.single O 1
  /-- Each place of a genus-one curve can be the origin of a Weierstrass chart. -/
  cubic {F : Type*} [Field F] [Algebra qbar F] [IsCurve qbar F]
    (h : genus qbar F = 1) (O : Place qbar F) :
    Nonempty (CubicData O)

end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
