/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Tactic.NormNum.Core
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Normalization of the lattice invariants -/

public section

open UpperHalfPlane ModularForm EisensteinSeries

namespace AbcDConjecture.EntireImages

/-- The Eisenstein modular forms give the invariants of the lattice of an upper-half-plane point. -/
theorem exists_periodPair_invariants (τ : ℍ) : ∃ L : PeriodPair,
    L.g₂ = (4 * (Real.pi : ℂ) ^ 4 / 3) * E₄ τ ∧
    L.g₃ = (8 * (Real.pi : ℂ) ^ 6 / 27) * E₆ τ := by
  have hindep : LinearIndependent ℝ ![(τ : ℂ), 1] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have him : a * (τ : ℂ).im = 0 := by
      simpa [Complex.add_im, Complex.smul_im, smul_eq_mul] using congrArg Complex.im hab
    have ha := (mul_eq_zero.mp him).resolve_right τ.coe_im_pos.ne'
    exact ⟨ha, by
      simpa [ha, Complex.smul_re] using congrArg Complex.re hab⟩
  let L : PeriodPair := ⟨τ, 1, hindep⟩
  have hG (k : ℕ) (hk : 3 ≤ k) : L.G k = 2 * riemannZeta k * E hk τ := by
    let e := (finTwoArrowEquiv ℤ).trans L.latticeEquivProd.symm.toEquiv
    calc
      L.G k = ∑' v : Fin 2 → ℤ, ((e v : ℂ) ^ k)⁻¹ := (e.tsum_eq _).symm
      _ = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
        refine tsum_congr fun v ↦ ?_
        change (((L.latticeEquivProd.symm (finTwoArrowEquiv ℤ v)).1 : ℂ) ^ k)⁻¹ = _
        rw [L.latticeEquiv_symm_apply]
        simp [L, eisSummand, zpow_neg, zpow_natCast]
      _ = riemannZeta k * eisensteinSeries (N := 1) 0 k τ :=
        tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
      _ = 2 * riemannZeta k * E hk τ := by
        change _ = _ * ((1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ)
        ring1
  have hz4 : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
    rw [show (4 : ℂ) = 2 * (↑(2 : ℕ) : ℂ) by norm_num,
      riemannZeta_two_mul_nat (by decide : (2 : ℕ) ≠ 0)]
    norm_num [bernoulli, Nat.factorial]
    ring1
  have hz6 : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
    have hB : bernoulli' 6 = (1 : ℚ) / 42 := by
      have hB5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
      rw [bernoulli'_def]
      norm_num [Finset.sum_range_succ, hB5, show Nat.choose 6 2 = 15 by decide,
        show Nat.choose 6 4 = 15 by decide]
    rw [show (6 : ℂ) = 2 * (↑(3 : ℕ) : ℂ) by norm_num,
      riemannZeta_two_mul_nat (by decide : (3 : ℕ) ≠ 0)]
    norm_num [bernoulli, hB, Nat.factorial]
    ring1
  refine ⟨L, ?_, ?_⟩
  · rw [PeriodPair.g₂, hG 4 (by decide)]
    rw [show ((4 : ℕ) : ℂ) = 4 by norm_num, hz4]
    ring1
  · rw [PeriodPair.g₃, hG 6 (by decide)]
    rw [show ((6 : ℕ) : ℂ) = 6 by norm_num, hz6]
    ring1

end AbcDConjecture.EntireImages
