/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Scene
public import AbcDConjecture.ABC.Cost.Stack
public import AbcDConjecture.ABC.Cost.Tail
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.Transcendence.Tensor.Layout
public import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
public import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.StackTensor
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import AbcDConjecture.ABC.Cost.TailCuts
import AbcDConjecture.ABC.Cost.TailRectangle
import all AbcDConjecture.ABC.Cost.TailResult
import AbcDConjecture.ABC.Cost.UpperBasic
import AbcDConjecture.ABC.ScaleBounds
import AbcDConjecture.ABC.ScaleLogs
import AbcDConjecture.Transcendence.MatrixApprox.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Price saving on the stacked tail

The rectangle bound controls the price of the stacked tail by the rank bounds on its two cuts.

The horizontal log-rank estimate pays:
* the log sizes of the multi-channel transport and packet input legs;
* a signed adjustment: overhead of at most 2 per channel for the patterns,
  with a saving of S^185/2 per channel in each pattern.

The vertical log rank includes the label and both mask tuples. Its contribution to price is
multiplied by the short side `1/S^40` and is of order `S^180` per channel. The transport retains a
net saving after the packet aspect-ratio cost.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice

open AbcDConjecture.ABC AbcDConjecture.Transcendence.Tensor
open AbcDConjecture.ABC.Cost hiding Data stack horizontal_rank vertical_rank aspect
open Fintype (card)
open Real (log exp)

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
    r.Fminus r.Fplus

private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => (d.R i j).map r.red) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, AbcDConjecture.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

/-- The packet aspect bound after taking one copy per channel. -/
public theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

/-- The price of the stacked tensor before restoring the mask factors, with the midpoint bound. -/
public theorem tailBound
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180) := by
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))

end AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice
