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
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Order.Filter.Cofinite
import AbcDConjecture.ABC.Curve.HomogeneousEvaluation
import AbcDConjecture.Transcendence.Shared.EffectiveNull.Linear
import AbcDConjecture.Transcendence.Shared.LinearNormalization
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Generic slopes for a plane equation

For slope `a`, put `z = y - a * x`. In the new coordinates `(z, x)`, the degree in `x`
is the total plane degree for all but finitely many slopes.
-/

public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.Curve

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Shared.LinearNormalization
open Polynomial Filter

/-- The projection `y - a * x` evaluated at the tuple `r`. -/
@[expose] def proj (a : qbar) {R : Type} [CommRing R] [Algebra qbar R] (r : Fin 2 → R) : R :=
  r 1 - algebraMap qbar R a * r 0

private def shearHom (a : qbar) : Poly →ₐ[qbar] qbar[X][X] :=
  MvPolynomial.aeval ![X, C X + algebraMap qbar _ a * X]

private lemma eval_shearHom (a : qbar) {R : Type} [CommRing R] [Algebra qbar R]
    (r : Fin 2 → R) :
    (aevalTower (aeval (proj a r)) (r 0)).comp (shearHom a) = MvPolynomial.aeval r := by
  ext i
  rw [AlgHom.comp_apply, shearHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  fin_cases i
  · exact aevalTower_X _ _
  · change aevalTower _ _ (C X + _) = _
    rw [map_add, aevalTower_C, aeval_X, map_mul, AlgHom.commutes, aevalTower_X]
    exact sub_add_cancel ..

/-- The polynomial algebra equivalence given by substitution `y = z + a * x`. -/
def shear (a : qbar) : Poly ≃ₐ[qbar] qbar[X][X] :=
  AlgEquiv.ofAlgHom (shearHom a)
    (aevalTower (aeval (proj a MvPolynomial.X)) (MvPolynomial.X 0))
    (by
      apply algHom_ext'
      · apply algHom_ext
        change shearHom a (aevalTower (aeval (proj a MvPolynomial.X)) _ (C X)) = C X
        rw [aevalTower_C, aeval_X, proj, map_sub, map_mul, AlgHom.commutes, shearHom,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
          (add_sub_cancel_right (C (X : qbar[X])) (algebraMap qbar qbar[X][X] a * X))
      · change shearHom a (aevalTower (aeval (proj a MvPolynomial.X)) _ X) = X
        rw [aevalTower_X, shearHom, MvPolynomial.aeval_X]
        rfl)
    (by rw [eval_shearHom]; ext1; apply MvPolynomial.aeval_X)

/-- Evaluating in the sheared coordinates equals evaluating at the original tuple. -/
lemma eval_shear (a : qbar) {R : Type} [CommRing R] [Algebra qbar R]
    (r : Fin 2 → R) (p : Poly) :
    aevalTower (aeval (proj a r)) (r 0) (shear a p) = MvPolynomial.aeval r p :=
  DFunLike.congr_fun (eval_shearHom a r) p

private lemma generic_direction (s : Curve) :
    ∀ᶠ a : qbar in cofinite, MvPolynomial.eval ![1, a]
      (MvPolynomial.homogeneousComponent s.m s.poly) ≠ 0 := by
  let q := MvPolynomial.homogeneousComponent s.m s.poly
  let p : qbar[X] := MvPolynomial.aeval ![1, X] q
  have he (a : qbar) : p.eval a = MvPolynomial.eval ![1, a] q := by
    rw [← coe_aeval_eq_eval]
    unfold p
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext i
    fin_cases i <;> simp
  have hp : p ≠ 0 := by
    obtain ⟨v, hv, hv'⟩ :=
      AbcDConjecture.Transcendence.EffectiveNull.LinearNormalization.exists_direction
        s.valid.irr.ne_zero
    have hvscale : v 0 • ![1, v 1 / v 0] = v := by
      funext i
      fin_cases i
      · change v 0 * 1 = v 0
        exact mul_one _
      · change v 0 * (v 1 / v 0) = v 1
        exact mul_div_cancel₀ _ hv
    intro h
    apply hv'
    rw [← hvscale, AbcDConjecture.ABC.Curve.eval_smul
      (MvPolynomial.homogeneousComponent_isHomogeneous ..)]
    change v 0 ^ s.m * MvPolynomial.eval ![1, v 1 / v 0] q = 0
    rw [← he, h, eval_zero, mul_zero]
  filter_upwards [eventually_eval_ne_zero_cofinite hp] with a ha
  rwa [he] at ha

/-- For all but finitely many slopes, the degree in `x` after shearing is the plane degree. -/
lemma generic_shear_degree (s : Curve) :
    ∀ᶠ a : qbar in cofinite, (shear a s.poly).natDegree = s.m := by
  filter_upwards [generic_direction s] with a ha
  have h : shear a s.poly = line s.poly ![0, X] ![1, a] := by
    change MvPolynomial.aeval ![X, C X + algebraMap qbar _ a * X] s.poly = _
    unfold line
    congr 2
    funext i
    fin_cases i <;> simp
  rw [h]
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_line_le ..) ?_
  unfold m
  rw [coeff_line_totalDegree]
  exact (_root_.map_ne_zero _).mpr ha

end AbcDConjecture.Vojta.Unbounded.Four.Curve
