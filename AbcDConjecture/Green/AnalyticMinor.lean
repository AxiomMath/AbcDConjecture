/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Cofactors
public import AbcDConjecture.Green.Field.Basic
public import AbcDConjecture.Green.Field.Derivation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.DiscreteSubset
import AbcDConjecture.Green.MinorProximity
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Filter.Germ.Basic

/-!
# Analytic bounds for normalized meromorphic minors

The determinant of the analytic logarithmic jets represents the normalized minor in the
meromorphic field. Thus a proximity estimate for the raw determinant also bounds the minor.
-/

namespace AbcDConjecture.Green

open Asymptotics Filter MeasureTheory MeromorphicOn.GermRing Real ValueDistribution

private theorem meromorphic_iteratedDeriv_out (a : Mero) (n : ℕ) :
    Meromorphic (iteratedDeriv n (out a)) := by
  rw [iteratedDeriv_eq_iterate]
  exact (meromorphic_out a).iterated_deriv

private theorem meroDeriv_pow_eq_toGerm (a : Mero) (n : ℕ) :
    (meroDeriv.toLinearMap ^ n) a = toGerm (meromorphic_iteratedDeriv_out a n) := by
  induction n with
  | zero => simp [iteratedDeriv_zero, toGerm_out]
  | succ n ih =>
    rw [Module.End.iterate_succ', LinearMap.comp_apply, ih, Derivation.coeFn_coe,
      meroDeriv_toGerm]
    apply Subtype.ext
    exact congrArg (fun f : ℂ → ℂ ↦ (f : Germ (codiscrete ℂ) ℂ)) iteratedDeriv_succ.symm

/-- A normalized minor is represented, away from a closed discrete set, by the signed
pointwise determinant of the logarithmic jets of its retained columns. -/
public theorem out_normMinor_eventuallyEq {m : ℕ} (y : Fin (m + 1) → Mero)
    (j : Fin (m + 1)) :
    out (normMinor meroDeriv y j) =ᶠ[codiscrete ℂ] fun z ↦ (-1 : ℂ) ^ j.val *
      (Matrix.of fun i l : Fin m ↦
        iteratedDeriv i.val (out (y (j.succAbove l))) z / out (y (j.succAbove l)) z).det := by
  let A : Matrix (Fin m) (Fin m) (ℂ → ℂ) := Matrix.of fun i l ↦
    iteratedDeriv i.val (out (y (j.succAbove l))) / out (y (j.succAbove l))
  let B : Matrix (Fin m) (Fin m) Mero := Matrix.of fun i l ↦
    (meroDeriv.toLinearMap ^ i.val) (y (j.succAbove l)) / y (j.succAbove l)
  let φ : (ℂ → ℂ) →+* Germ (codiscrete ℂ) ℂ := Germ.coeRingHom _
  let ψ : Mero →+* Germ (codiscrete ℂ) ℂ := (MeromorphicOn.germRing ℂ Set.univ).subtype
  have hA (z : ℂ) : A.det z = (Matrix.of fun i l : Fin m ↦
      iteratedDeriv i.val (out (y (j.succAbove l))) z / out (y (j.succAbove l)) z).det :=
    (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z).map_det A
  have hAB : φ.mapMatrix A = ψ.mapMatrix B := by
    ext i l
    let a := y (j.succAbove l)
    change ((iteratedDeriv i.val (out a) / out a : ℂ → ℂ) :
      Germ (codiscreteWithin (Set.univ : Set ℂ)) ℂ) =
      ((meroDeriv.toLinearMap ^ i.val) a / a : Mero).val
    rw [Germ.coe_div, MeromorphicOn.GermRing.coe_div, meroDeriv_pow_eq_toGerm,
      coe_toGerm, coe_out]
  refine (out_eventuallyEq ?_).symm
  change φ (fun z ↦ _) = ψ (normMinor meroDeriv y j)
  simp_rw [← hA]
  rw [normMinor_eq_det]
  change φ ((-1 : ℂ → ℂ) ^ j.val * A.det) = ψ ((-1 : Mero) ^ j.val * B.det)
  simp only [map_mul, map_pow, map_neg, map_one, RingHom.map_det, hAB]

/-- The proximity of a normalized minor is bounded by the logarithm of any common characteristic
majorant plus `log r`, outside a set of radii of finite measure. -/
public theorem isBigO_proximity_normMinor {m : ℕ} (y : Fin (m + 1) → Mero)
    (j : Fin (m + 1)) {H : ℝ → ℝ}
    (hH : ∀ i r, 1 ≤ r → characteristic (out (y i)) ⊤ r ≤ H r) :
    proximity (out (normMinor meroDeriv y j)) ⊤ =O[volume.cofinite ⊓ atTop]
      (fun r ↦ log⁺ (H r) + Real.log r) := by
  refine proximity_isBigO_of_eventuallyEq_codiscrete inf_le_right
    (out_normMinor_eventuallyEq y j) ?_
  exact proximity_mul_det_iteratedDeriv_div_isBigO
    (fun l ↦ out (y (j.succAbove l))) (fun i : Fin m ↦ i.val)
    (fun l ↦ meromorphic_out (y (j.succAbove l))) (fun l ↦ hH (j.succAbove l))
    (by simp only [norm_neg_pow, norm_one, one_pow])

end AbcDConjecture.Green
