/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Galois
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Images.OpenHeight
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Places
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases

/-! # Remark 6.2: conjugating coefficients of a curve with dense rational points -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Vojta.Unbounded.Four

/-- For Remark 6.2, a curve with infinitely many rational points has lifts of scalar conjugation
that fix its chart coordinates. -/
public theorem exists_scalar_lift (s : Curve)
    (hinf : {x ∈ locus s.poly | ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)}.Infinite)
    (σ : qbar ≃ₐ[ℚ] qbar) : ∃ e : s.Fn ≃+* s.Fn,
      (∀ b, e (algebraMap qbar s.Fn b) = algebraMap qbar s.Fn (σ b)) ∧
      ∀ i, e (s.χ i) = s.χ i := by
  let τ : Poly ≃+* Poly := MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv
  have hclosed : Closed (locus (τ s.poly)) :=
    ⟨{τ s.poly}, by simp [locus]⟩
  have hsub : locus s.poly ⊆ locus (τ s.poly) := by
    by_contra hproper
    obtain ⟨x, hx, hxout, hxrat, -⟩ :=
      exists_large_height_off_closed ⊥ s hinf hclosed hproper 0
    have hfix : σ.toRingEquiv.toRingHom ∘ x = x := by
      funext i
      have hi : x i ∈ (⊥ : IntermediateField ℚ qbar) := by
        fin_cases i
        · exact hxrat 1
        · exact hxrat 2
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hi
      change σ (x i) = x i
      rw [← ha]
      exact σ.commutes a
    have hev := MvPolynomial.map_eval σ.toRingEquiv.toRingHom x s.poly
    rw [hfix, hx.2, map_zero] at hev
    exact hxout ⟨hx.1, hev.symm⟩
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  have ha : Associated s.poly (τ s.poly) :=
    s.valid.irr.associated_of_dvd (s.valid.irr.map τ) (s.dvd_of_locus_subset hsub)
  have hI : s.ideal = s.ideal.map (τ : Poly →+* Poly) := by
    rw [Curve.ideal, Ideal.map_span, Set.image_singleton]
    exact Ideal.span_singleton_eq_span_singleton.mpr ha
  let e₀ : s.CoordRing ≃+* s.CoordRing := Ideal.quotientEquiv _ _ τ hI
  let e : s.Fn ≃+* s.Fn :=
    IsFractionRing.ringEquivOfRingEquiv (A := s.CoordRing) (B := s.CoordRing) e₀
  let j : s.CoordRing →+* s.Fn := @algebraMap _ _ _ _ (Curve.instCoordRingAlgebraFn s)
  have he (p : Poly) : e (j (Ideal.Quotient.mk s.ideal p)) =
      j (Ideal.Quotient.mk s.ideal (τ p)) := by
    calc
      _ = j (e₀ (Ideal.Quotient.mk s.ideal p)) :=
        IsFractionRing.ringEquivOfRingEquiv_algebraMap (A := s.CoordRing) (B := s.CoordRing) e₀ _
      _ = _ := congrArg j (Ideal.quotientEquiv_mk s.ideal s.ideal τ hI p)
  refine ⟨e, fun b ↦ ?_, fun i ↦ ?_⟩
  · simp only [IsScalarTower.algebraMap_apply qbar s.CoordRing s.Fn]
    change e (j (Ideal.Quotient.mk s.ideal (MvPolynomial.C b))) =
      j (Ideal.Quotient.mk s.ideal (MvPolynomial.C (σ b)))
    rw [he]
    simp only [τ, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rfl
  · simpa only [Curve.χ, τ, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X]
      using he (MvPolynomial.X i)

end AbcDConjecture.Images
