/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.LiminfLimsup

/-! # A zero of a positive-weight form with nonzero cusp limit -/

public section

open Filter UpperHalfPlane
open scoped MatrixGroups ModularForm Topology

namespace AbcDConjecture.EntireImages

/-- A positive weight form nonzero at the cusp has an interior zero. -/
theorem exists_zero_of_cusp_limit {k : ℤ} (hk : 0 < k) (f : ModularForm 𝒮ℒ k)
    {v : ℂ} (hv : v ≠ 0) (hf : Tendsto f atImInfty (𝓝 v)) : ∃ τ : ℍ, f τ = 0 := by
  by_contra! hne
  have hslash (γ : SL(2, ℤ)) : ((⇑f)⁻¹ ∣[-k] γ) = (⇑f)⁻¹ := by
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    have hγf : (⇑f ∣[k] γ) = ⇑f := f.slash_action_eq' _ hγ
    have h := ModularForm.div_slash_SL2 0 k γ 1 (⇑f)
    rw [ModularForm.is_invariant_one, hγf] at h
    simpa only [zero_sub, one_div] using h
  have hlim : Tendsto (⇑f)⁻¹ atImInfty (𝓝 v⁻¹) := (tendsto_inv₀ hv).comp hf
  let g : ModularForm 𝒮ℒ (-k) :=
    { toFun := (⇑f)⁻¹
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hslash γ
      holo' := f.holo'.inv hne
      bdd_at_cusps' := fun hc ↦ (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ by
        rw [hslash γ]
        exact hlim.norm.isBoundedUnder_le.isBigO_one ℝ }
  have hg := ModularFormClass.levelOne_neg_weight_eq_zero (neg_neg_of_pos hk) g
  exact inv_ne_zero (hne UpperHalfPlane.I) (congrFun hg UpperHalfPlane.I)

end AbcDConjecture.EntireImages
