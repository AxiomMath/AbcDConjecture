/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Model heights with the relative degree denominator -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField
open AbcDConjecture.Vojta

namespace AbcDConjecture.Normalization

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
variable {F : Type} [Field F] [NumberField F] [Algebra k F] {L : X.Modules}

/-- The model height formula at a fibre coordinate, divided by the degree over the ground field. -/
def relativeFormula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b)
    (y : Pt π F) (a : F) : ℝ :=
  ((∑ᶠ w, logAbsoluteNorm w * ord m b y w a) -
    (∑ w : InfinitePlace F, w.mult *
      Real.log (H.scale (Spec.map (CommRingCat.ofHom w.embedding) ≫ y.val) * ‖w.embedding a‖))) /
    Module.finrank k F

attribute [local instance] FieldOfDefinition.num

/-- A Weil height up to bounded error from the relative model formula on minimal descents. -/
def RelativeWeil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
  ∃ (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (C : ℝ),
    ∀ (x : AlgPt π) (P : FieldOfDefinition x), |h x - relativeFormula m b H P.desc 1| ≤ C

private theorem relativeFormula_div_finrank (m : Model π L) (b : StalkCoordinates L)
    (H : Hermitian π b) (y : Pt π F) (a : F) :
    relativeFormula m b H y a / (Module.finrank ℚ k : ℝ) = formula m b H y a := by
  rw [relativeFormula, formula, ← div_mul_eq_div_div, ← Module.finrank_mul_finrank ℚ k F,
    Nat.cast_mul, mul_comm (Module.finrank k F : ℝ)]

/-- Dividing a relative Weil representative by the degree of the ground field gives exactly
an absolute Weil representative of the same line bundle. -/
theorem relativeWeil_iff (h : AlgPt π → ℝ) :
    RelativeWeil L h ↔ Weil L (fun x => h x / (Module.finrank ℚ k : ℝ)) := by
  have hq : 0 < (Module.finrank ℚ k : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  constructor
  · rintro ⟨m, b, H, C, hC⟩
    refine ⟨m, b, H, C / (Module.finrank ℚ k : ℝ), fun x P => ?_⟩
    rw [← relativeFormula_div_finrank, ← sub_div, abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right (hC x P) hq.le
  · rintro ⟨m, b, H, C, hC⟩
    refine ⟨m, b, H, C * (Module.finrank ℚ k : ℝ), fun x P => ?_⟩
    have hP := hC x P
    rw [← relativeFormula_div_finrank, ← sub_div, abs_div, abs_of_pos hq] at hP
    exact (div_le_iff₀ hq).mp hP

end AbcDConjecture.Normalization
