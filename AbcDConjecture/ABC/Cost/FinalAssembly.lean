/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Data
public import AbcDConjecture.ABC.Cost.FocusSpec
public import AbcDConjecture.ABC.Cost.MarkedSpec
public import AbcDConjecture.ABC.Cost.RestoreSpec
public import AbcDConjecture.ABC.Cost.Stack
public import AbcDConjecture.ABC.Cost.StackBoundInterface
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.ABC.HeightPrice.Spec
public import AbcDConjecture.ABC.Probes
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Abstract
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.Defs
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.ABC.Cost.Copy
import AbcDConjecture.ABC.Cost.FinalNumbers
import AbcDConjecture.ABC.Cost.FinalSelect
import AbcDConjecture.ABC.Cost.FocusDefs
import AbcDConjecture.ABC.Cost.Scene
import AbcDConjecture.ABC.ScaleBounds
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Basic
import AbcDConjecture.Transcendence.Shared.LogCard
import AbcDConjecture.Transcendence.Tensor.Flat.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.WithBot
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Assembly of the price argument

A target label satisfying `LooseProbeData.Wins` forces a price jump. For a
smaller increment we can apply `MarkedBound`, choose a residue that permits
both decoding and recovery for the matching tensor, and derive a contradiction
from the activation inequality.

Effective abc uses the jump at one target. For classical abc all labels
satisfy the winning conditions, and a pigeonhole estimate gives a label
with a small increment.
-/

namespace AbcDConjecture.ABC.Cost

open AbcDConjecture.Transcendence AbcDConjecture.Transcendence.Tensor
open AbcDConjecture.ExtendedRiemannHypothesis
open Real (log)

private lemma aspect {σ : Scale} {K : Type} [Field K] [NumberField K] {d : Data K σ}
    {p : ℕ} [Fact p.Prime] (r : d.Residue p) :
    log (Nat.card (Fin σ.n → r.V)) ≤
      σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
  change logCard (Fin σ.n → r.V) ≤ σ.n * σ.S ^ 5 + logCard (Fin σ.n → r.B)
  rw [logCard_fun, logCard_fun, Nat.card_fin, ← mul_add,
    logCard_eq_log_fintype_card, logCard_eq_log_fintype_card]
  exact mul_le_mul_of_nonneg_left r.aspect (by positivity)

/-- Price jump at one target, after a nonempty list of cheap labels
(the cheapness needed here is just the separation condition in `Wins`,
relative to the target's height). We ask for decoding at all labels, as
will hold in the d=2 application. -/
@[expose] public def PriceJump : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K) (_menu : HeightPrice.Menu H) (_recover : Recovery H)
    (i : Fin σ.N) (_ipos : 1 ≤ i.val) (_wins : d.Wins i)
    (_tall : d.Tall (threshold σ)) (_dec : d.Decodable),
    H.real d.layout (algebraMap _ K ∘ d.U i.val) + 1 / σ.mstar <
      H.real d.layout (algebraMap _ K ∘ d.U (i.val + 1))

/-- A marked tensor with too small a price increment violates activation. -/
public theorem price_jump_of (stack : BoundSpec) (marked : MarkedBound)
    (test : TestSpec) (activate : Activation) :
    PriceJump := by
  intro K _ _ σ d H menu recover i ipos wins tall decodes
  by_contra! low
  have fee := marked d H i tall menu wins low
  obtain ⟨hU, hC⟩ := stack d H decodes
  specialize hU i.val ipos
  specialize hC i
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := test d r R back.mid (le_max_left ..) tailSize i
  refine (Final.mismatch σ hU.upper (aspect r)).not_ge ?_
  refine activate σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

/-- The stack price range and the mandatory price jumps rule out transport. -/
public theorem noTransport_of
    (prices : ∀ K : Type, ∀ [Field K] [NumberField K],
      ∃ H : ColdPrice K, HeightPrice.Menu H ∧ Recovery H)
    (stack : BoundSpec) (jump : PriceJump) :
    NoTransport := by
  intro σ
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d wins tall decodes
  obtain ⟨H, menu, recover⟩ := prices K
  obtain ⟨hU, _⟩ := stack d H decodes
  obtain ⟨i, ipos, step⟩ := small_step (σ := σ)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j)) (by
      linear_combination (hU _ σ.N_pos).upper + (hU 1 zero_lt_one).lower)
  refine (jump d H menu recover i ipos (wins i) tall decodes).not_ge (step.trans ?_)
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  gcongr
  exact le_mul_of_one_le_left hm.le (by norm_num)

end AbcDConjecture.ABC.Cost
