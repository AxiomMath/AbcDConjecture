/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Pi

/-!
# Finite free modules modulo X-a

Divisibility can be tested in basis coordinates. Reducing those coordinates
modulo `X - a` gives coordinates on the special fiber.
-/

public noncomputable section

namespace AbcDConjecture.ABC.Curve.Hurwitz.Local

open Polynomial Module

variable {ι : Type*} [Finite ι]

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

lemma exists_smul_iff (b : Basis ι R M) (d : R) (x : M) :
    (∃ y, x = d • y) ↔ (∀ i, d ∣ b.repr x i) := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact b.dvd_coord_smul i y d
  · intro h
    choose y hy using h
    refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, Basis.equivFun_apply]
    exact funext hy

lemma exists_smul_dual (b : Basis ι R M) (d : R) (l : Dual R M)
    (hl : ∀ x, d ∣ l x) :
    ∃ l', l = d • l' := by
  classical
  rw [exists_smul_iff b.dualBasis]
  exact fun i => (b.dualBasis_repr l i).symm ▸ hl (b i)

end General

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module k[X] M]
  [IsScalarTower k k[X] M]

/-- Reduction of coordinates modulo X-a. -/
def red (b : Basis ι k[X] M) (a : k) : M →ₗ[k] (ι → k) :=
  LinearMap.pi fun i => leval a ∘ₗ (b.coord i).restrictScalars k

omit [Finite ι] in
lemma red_apply (b : Basis ι k[X] M) (a : k) (x : M) (i : ι) :
    red b a x i = (b.repr x i).eval a := by
  exact leval_apply a (b.repr x i)

lemma red_surjective (b : Basis ι k[X] M) (a : k) :
    Function.Surjective (red b a) := by
  intro v
  obtain ⟨x, hx⟩ := b.equivFun.surjective (fun i => C (v i))
  rw [Basis.equivFun_apply] at hx
  refine ⟨x, funext fun i => ?_⟩
  rw [red_apply, congrFun hx i, eval_C]

lemma red_eq_zero (b : Basis ι k[X] M) (a : k) (x : M) :
    red b a x = 0 ↔ ∃ y, x = (X - C a) • y := by
  simp only [exists_smul_iff b, dvd_iff_isRoot, IsRoot.def,
    funext_iff, red_apply, Pi.zero_apply]

end AbcDConjecture.ABC.Curve.Hurwitz.Local
