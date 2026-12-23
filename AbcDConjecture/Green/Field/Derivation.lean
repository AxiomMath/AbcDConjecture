/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Field.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The derivation of global meromorphic germs

Complex differentiation descends to germs. Its kernel consists precisely of the constant germs.
-/

@[expose] public section

open Filter Set Topology MeromorphicOn.GermRing

namespace AbcDConjecture.Green

private theorem toGerm_deriv_congr {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[codiscrete ℂ] g) : toGerm hf.deriv = toGerm hg.deriv :=
  Subtype.ext (Germ.coe_eq.2 (hf.meromorphicOn.deriv_eventuallyEq_codiscreteWithin
    hg.meromorphicOn h))

/-- Complex differentiation acting on the field of global meromorphic germs. -/
noncomputable def meroDeriv : Derivation ℂ Mero Mero where
  toLinearMap :=
    { toFun := fun a ↦ toGerm (meromorphic_out a).deriv
      map_add' := fun a b ↦ by
        have ha := meromorphic_out a
        have hb := meromorphic_out b
        change toGerm (meromorphic_out (a + b)).deriv = toGerm ha.deriv + toGerm hb.deriv
        rw [toGerm_deriv_congr (meromorphic_out (a + b)) (ha.add hb) (out_add a b)]
        apply Subtype.ext
        change ((deriv (out a + out b) : ℂ → ℂ) : Germ (codiscrete ℂ) ℂ) =
          ((deriv (out a) + deriv (out b) : ℂ → ℂ) : Germ (codiscrete ℂ) ℂ)
        apply Germ.coe_eq.2
        filter_upwards [ha.meromorphicOn.analyticAt_mem_codiscreteWithin,
          hb.meromorphicOn.analyticAt_mem_codiscreteWithin] with z haz hbz
        exact deriv_add haz.differentiableAt hbz.differentiableAt
      map_smul' := fun c a ↦ by
        have hc : Meromorphic (fun _ : ℂ ↦ c) := meromorphicOn_univ.1 (MeromorphicOn.const c)
        have ha := meromorphic_out a
        change toGerm (meromorphic_out (c • a)).deriv = c • toGerm ha.deriv
        simp only [Algebra.smul_def]
        rw [toGerm_deriv_congr (meromorphic_out (algebraMap ℂ Mero c * a)) (hc.mul ha)
          ((out_mul _ _).trans ((out_algebraMap c).mul (EventuallyEq.refl _ _)))]
        apply Subtype.ext
        change ((deriv (fun z ↦ c * out a z)) : Germ (codiscrete ℂ) ℂ) =
          ((fun z ↦ c * deriv (out a) z) : Germ (codiscrete ℂ) ℂ)
        rw [deriv_const_mul_field'] }
  map_one_eq_zero' := by
    have h : Meromorphic (1 : ℂ → ℂ) := meromorphicOn_univ.1 (MeromorphicOn.const 1)
    change toGerm (meromorphic_out (1 : Mero)).deriv = 0
    rw [toGerm_deriv_congr (meromorphic_out (1 : Mero)) h out_one]
    apply Subtype.ext
    change (deriv (fun _ : ℂ ↦ (1 : ℂ)) : Germ (codiscrete ℂ) ℂ) = 0
    rw [deriv_const']
    rfl
  leibniz' := fun a b ↦ by
    have ha := meromorphic_out a
    have hb := meromorphic_out b
    change toGerm (meromorphic_out (a * b)).deriv = a * toGerm hb.deriv + b * toGerm ha.deriv
    rw [toGerm_deriv_congr (meromorphic_out (a * b)) (ha.mul hb) (out_mul a b)]
    apply Subtype.ext
    change _ = (a.val * _ + b.val * _ : Germ (codiscreteWithin (univ : Set ℂ)) ℂ)
    rw [← coe_out a, ← coe_out b]
    change ((deriv (out a * out b) : ℂ → ℂ) : Germ (codiscrete ℂ) ℂ) =
      ((out a * deriv (out b) + out b * deriv (out a) : ℂ → ℂ) : Germ (codiscrete ℂ) ℂ)
    apply Germ.coe_eq.2
    filter_upwards [ha.meromorphicOn.analyticAt_mem_codiscreteWithin,
      hb.meromorphicOn.analyticAt_mem_codiscreteWithin] with z haz hbz
    simpa only [Pi.add_apply, Pi.mul_apply, mul_comm (out b z), add_comm] using
      deriv_mul haz.differentiableAt hbz.differentiableAt

/-- Differentiating the class of a meromorphic function gives the class of its derivative. -/
@[simp]
theorem meroDeriv_toGerm {f : ℂ → ℂ} (hf : Meromorphic f) :
    meroDeriv (toGerm hf) = toGerm hf.deriv :=
  toGerm_deriv_congr (meromorphic_out (toGerm hf)) hf (out_eventuallyEq (coe_toGerm hf)).symm

/-- The kernel of complex differentiation on the meromorphic field is the image of `ℂ`. -/
theorem meroDeriv_eq_zero_iff (a : Mero) :
    meroDeriv a = 0 ↔ a ∈ Set.range (algebraMap ℂ Mero) := by
  constructor
  · intro h
    let f := out a
    have hf : Meromorphic f := meromorphic_out a
    have hzero : deriv f =ᶠ[codiscrete ℂ] 0 :=
      Germ.coe_eq.1 (congrArg Subtype.val h)
    let S : Set ℂ := {z | AnalyticAt ℂ f z ∧ deriv f z = 0}
    have han : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ f z :=
      hf.meromorphicOn.analyticAt_mem_codiscreteWithin
    have hS : ∀ᶠ z in codiscrete ℂ, z ∈ S := han.and hzero
    let : (codiscrete ℂ).NeBot := neBot_of_le (nhdsNE_le_codiscrete (0 : ℂ))
    obtain ⟨z, hz⟩ := hS.exists
    have hopen := (mem_codiscrete'.1 hS).1
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds hz)
    obtain ⟨c, hc⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero
      (convex_ball z r).isPreconnected
      (fun w hw ↦ (hsub hw).1.differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hsub hw).2)
    have hfc : Meromorphic (f - (fun _ ↦ c)) :=
      hf.sub (meromorphicOn_univ.1 (MeromorphicOn.const c))
    have hloc : (f - (fun _ ↦ c)) =ᶠ[𝓝[≠] z] 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr)] with w hw
      exact sub_eq_zero.2 (hc w hw)
    have heq := hfc.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.1
      ⟨z, meromorphicOrderAt_eq_top_iff.2 hloc⟩
    refine ⟨c, Subtype.ext ?_⟩
    rw [← coe_out a]
    apply Germ.coe_eq.2
    exact heq.mono fun w hw ↦ (sub_eq_zero.1 hw).symm
  · rintro ⟨c, rfl⟩
    exact meroDeriv.map_algebraMap c

end AbcDConjecture.Green
