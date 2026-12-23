/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.GroupDefs
public import AbcDConjecture.ABC.Transport.Core
public import AbcDConjecture.Transcendence.Shared.MvPolynomial.Norm
public import AbcDConjecture.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.CentralShift
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.Grid
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.JetIndex
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.Parameters
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.TaylorMatrix
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Exponential
import AbcDConjecture.ABC.Decoder.Root
import AbcDConjecture.ABC.Transport.BoxArithmetic
import AbcDConjecture.ABC.Transport.BoxBoundary
import AbcDConjecture.ABC.Transport.BoxDilation
import AbcDConjecture.ABC.Transport.BoxSpec
import AbcDConjecture.ABC.Transport.Match
import AbcDConjecture.LinearAlgebra.Unitriangular.Basic
import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.CoefficientBounds
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Basic

/-!
# Absorbing a grid motion into a box

At a sufficiently large box scale, right multiplication by the Taylor matrix at a grid node
has a matching with the original box up to the prescribed loss. The matching survives change
of rings.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.Central

open Real AbcDConjecture.ABC.Decoder AbcDConjecture.ABC.Transport BoxAux
  AbcDConjecture.LinearAlgebra

variable {d : ℕ} {L T : ℝ}

private theorem envelope (hd : 1000 ≤ d) (hL : (d : ℝ) ^ 4 ≤ L) (hT : L ≤ T)
    {z : G d ℤ} (hz : ∀ e : Root d, |(entry (R := ℤ) z e : ℝ)| ≤ exp (T / 2)) :
    Match (fun x : Box d T => x.val) (fun x => x.val * z) (slack d L) := by
  have sc := Scales.of_ge hd hL
  have hT0 : 0 ≤ T := sc.L_nonneg.trans hT
  have small : Bound (dil T z - 1) (-(L / (8 * d))) := by
    refine bound_dil_sub fun e => (hz e).trans <| exp_le_exp.mpr ?_
    have hw : (1 : ℝ) ≤ e.step := by exact_mod_cast e.step_pos
    linarith only [le_mul_of_one_le_left hT0 hw, hT, sc.large_gap, sc.d_nonneg]
  obtain ⟨p, hp⟩ := (Box.match_right sc small).symm
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))⟩
  linear_combination (3 / 8) * sc.d_nonneg

open MvPolynomial AlgebraicTransport.Hermite
open scoped AbcDConjecture.Transcendence.MvPolynomialNorm

theorem Parameters.absorb {r s D : ℕ} {a W : ℝ} (p : Parameters r d a L)
    (J : JetIndex s r d) (hd : 1000 ≤ d) (hL : (d : ℝ) ^ 4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2)
    (hs : s ≤ D) (pos : 1 ≤ D) (sq : (D : ℝ) ^ 2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (R : Type) [CommRing R]
    (c : Color r (nodes p.σ D) p.M) (j : Node r (nodes p.σ D)) :
    Match (box R d T) (fun x => box R d T x * J.motion (paint f c) (point R j)) (slack d L) := by
  have small := J.palette_bound p.slope_nonneg (p.nodes_le pos) hW hs pos sq deg size c j
  have source := envelope hd hL hT fun e => (small e).trans (exp_le_exp.mpr range)
  have cast : Int.castRingHom R ∘ point ℤ j = point R j := by
    ext; simp [point]
  unfold box
  simpa only [map_mul, J.map_motion, cast]
    using source.map (Unitriangular.map (Int.castRingHom R))

end AbcDConjecture.Vojta.Unbounded.LinearForms.Central
