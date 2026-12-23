/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.DistinguishedTerm
import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.UniformBounds
import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.SingleTest
import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Residue
import AbcDConjecture.ABC.HeightPrice.Close
import AbcDConjecture.ABC.Cost.UpperRecovery
import AbcDConjecture.ABC.Cost.FocusResult
import AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice.Tail
import AbcDConjecture.ABC.Cost.FinalNumbers
import AbcDConjecture.ABC.Cost.Copy
import AbcDConjecture.ABC.ScaleBounds
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Basic

/-!
# The transport price obstruction

Given a price with menu and recovery, choose the pivotal label
entirely upstairs by `markedTensorBound`. Then choose a single residue
good both for decoding and for recovering on one fixed tensor (the
matching tensor for that label). Test there, and observe that the
activation inequality is a numerical contradiction.
-/

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice

open AbcDConjecture.ABC AbcDConjecture.ExtendedRiemannHypothesis
open AbcDConjecture.Transcendence.Tensor
open AbcDConjecture.ABC.Cost hiding NoTransport
open Real (log)

/-- A growth bound for the pivotal label. -/
private lemma price_growth {σ : Scale} {P y x : ℝ}
    (hy : y ≤ P) (hx : P - 3 * σ.n * σ.S ^ 120 ≤ x) :
    y - x ≤ 100 * σ.n * σ.B := by
  have := σ.S_gt_one.le
  calc
    _ ≤ 3 * σ.n * σ.S ^ 120 := by linear_combination hy + hx
    _ ≤ _ := by unfold Scale.B; gcongr <;> norm_num

/-- Incompatibility of transport and saving, via the tensor-height obstruction. -/
public theorem noTransport : NoTransport := by
  intro σ
  obtain ⟨h₀, pick⟩ := markedTensorBound σ
  refine ⟨h₀, ?_⟩
  intro K _ _ d tall decodes
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  have recover : Recovery H := recovery_of_productFormulaAt H pf
  obtain ⟨hU, hC⟩ := d.inRange_both H decodes
  obtain ⟨i, ipos, fee⟩ := pick d H tall menu
    (price_growth (hU _ σ.N_pos).upper (hU 1 zero_lt_one).lower)
  specialize hU i.val ipos
  specialize hC i
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := cheapTest d r R back.mid (le_max_left ..) tailSize i
  have size :
      log (Nat.card (Fin σ.n → r.V)) ≤
        σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
    simpa only [Nat.card_eq_fintype_card] using aspect d r
  refine (Final.mismatch σ hU.upper size).not_ge ?_
  refine activation σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

end AbcDConjecture.Vojta.Unbounded.LinearForms.TransportPrice
