/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.EntireImages.LatticeInvariants
public import AbcDConjecture.EntireImages.ModularZero
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Defs.Filter

/-! # Existence of lattice invariants of prescribed scale -/

public section

open Filter ModularForm UpperHalfPlane
open scoped MatrixGroups Topology

namespace AbcDConjecture.EntireImages

/-- The coefficients of every nonsingular complex short cubic agree, up to a scale change,
with the invariants of a period pair. -/
theorem exists_matching_periodPair (a b : ℂ) (hab : a ^ 3 ≠ 27 * b ^ 2) :
    ∃ (L : PeriodPair) (u : ℂ), u ≠ 0 ∧ a = u ^ 4 * L.g₂ ∧ b = u ^ 6 * L.g₃ := by
  let A : ℂ := 4 * (Real.pi : ℂ) ^ 4 / 3
  let B : ℂ := 8 * (Real.pi : ℂ) ^ 6 / 27
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA : A ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)) (by norm_num)
  have hB : B ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)) (by norm_num)
  have hAB : A ^ 3 = 27 * B ^ 2 := by
    dsimp [A, B]
    ring
  let f : ModularForm 𝒮ℒ 12 :=
    (b ^ 2 * A ^ 3) • (E₄.pow 3).mcast (by decide) -
      (a ^ 3 * B ^ 2) • (E₆.pow 2).mcast (by decide)
  have hf (τ : ℍ) : f τ = b ^ 2 * A ^ 3 * E₄ τ ^ 3 - a ^ 3 * B ^ 2 * E₆ τ ^ 2 := by
    simp only [f, sub_apply, smul_apply, smul_eq_mul, coe_mcast, coe_pow, Pi.pow_apply]
  have hv : b ^ 2 * A ^ 3 - a ^ 3 * B ^ 2 ≠ 0 := by
    rw [hAB, ← mul_assoc, mul_comm (b ^ 2) 27, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (pow_ne_zero _ hB)
  have hE₄ : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) :=
    EisensteinSeries.tendsto_E_atImInfty (k := 4)
  have hE₆ : Tendsto (E₆ : ℍ → ℂ) atImInfty (𝓝 1) :=
    EisensteinSeries.tendsto_E_atImInfty (k := 6)
  have hlim : Tendsto f atImInfty (𝓝 (b ^ 2 * A ^ 3 - a ^ 3 * B ^ 2)) := by
    rw [show (f : ℍ → ℂ) = _ from funext hf]
    simpa only [one_pow, mul_one] using
      ((hE₄.pow 3).const_mul (b ^ 2 * A ^ 3)).sub ((hE₆.pow 2).const_mul (a ^ 3 * B ^ 2))
  obtain ⟨τ, hτ⟩ := exists_zero_of_cusp_limit (by decide) f hv hlim
  obtain ⟨L, h₂, h₃⟩ := exists_periodPair_invariants τ
  change L.g₂ = A * E₄ τ at h₂
  change L.g₃ = B * E₆ τ at h₃
  have hmatch : b ^ 2 * L.g₂ ^ 3 = a ^ 3 * L.g₃ ^ 2 := by
    rw [hf] at hτ
    simpa only [h₂, h₃, mul_pow, ← mul_assoc] using sub_eq_zero.mp hτ
  have hnd (hg₂ : L.g₂ = 0) (hg₃ : L.g₃ = 0) : False := by
    have hz₂ := (mul_eq_zero.mp (h₂.symm.trans hg₂)).resolve_left hA
    have hz₃ := (mul_eq_zero.mp (h₃.symm.trans hg₃)).resolve_left hB
    apply discriminant_ne_zero τ
    simp [discriminant_eq_E₄_cube_sub_E₆_sq, hz₂, hz₃]
  have root {x : ℂ} (hx : x ≠ 0) {n : ℕ} (hn : 0 < n) : ∃ u : ℂ, u ≠ 0 ∧ u ^ n = x := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x hn
    exact ⟨u, fun hu₀ ↦ hx (hu.symm.trans ((pow_eq_zero_iff hn.ne').mpr hu₀)), hu⟩
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb ↦ hab (by simp [ha, hb])
    have hg₂ : L.g₂ = 0 := by simpa [ha, hb, pow_eq_zero_iff] using hmatch
    have hg₃ : L.g₃ ≠ 0 := hnd hg₂
    obtain ⟨u, hu, hu₆⟩ := root (div_ne_zero hb hg₃) (n := 6) (by decide)
    exact ⟨L, u, hu, by simp [ha, hg₂], ((eq_div_iff hg₃).mp hu₆).symm⟩
  by_cases hb : b = 0
  · have hg₃ : L.g₃ = 0 := by simpa [ha, hb, pow_eq_zero_iff] using hmatch
    have hg₂ : L.g₂ ≠ 0 := fun hg₂ ↦ hnd hg₂ hg₃
    obtain ⟨u, hu, hu₄⟩ := root (div_ne_zero ha hg₂) (n := 4) (by decide)
    exact ⟨L, u, hu, ((eq_div_iff hg₂).mp hu₄).symm, by simp [hb, hg₃]⟩
  have hg₂ : L.g₂ ≠ 0 := by
    intro hg₂
    exact hnd hg₂ (by simpa [hg₂, ha, pow_eq_zero_iff] using hmatch)
  have hg₃ : L.g₃ ≠ 0 := by
    intro hg₃
    exact hnd (by simpa [hg₃, hb, pow_eq_zero_iff] using hmatch) hg₃
  let r := a / L.g₂
  let s := b / L.g₃
  have hr : r ≠ 0 := div_ne_zero ha hg₂
  have hs : s ≠ 0 := div_ne_zero hb hg₃
  have hrs : r ^ 3 = s ^ 2 := by
    dsimp [r, s]
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hg₂) (pow_ne_zero _ hg₃)]
    exact hmatch.symm
  obtain ⟨u, hu, hu₂⟩ := root (div_ne_zero hs hr) (n := 2) (by decide)
  have hu₄ : u ^ 4 = r := calc
    u ^ 4 = (u ^ 2) ^ 2 := by ring
    _ = r := by
      rw [hu₂, div_pow, ← hrs, div_eq_iff (pow_ne_zero _ hr)]
      ring
  have hu₆ : u ^ 6 = s := calc
    u ^ 6 = u ^ 4 * u ^ 2 := by ring
    _ = s := by rw [hu₄, hu₂, mul_comm, div_mul_cancel₀ _ hr]
  exact ⟨L, u, hu, ((eq_div_iff hg₂).mp hu₄).symm, ((eq_div_iff hg₃).mp hu₆).symm⟩

end AbcDConjecture.EntireImages
