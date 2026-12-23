/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Liouville

/-! # The finite values of a Weierstrass function -/

public section

namespace AbcDConjecture.EntireImages

open scoped Topology

/-- Away from the lattice the Weierstrass function attains every complex value. -/
theorem exists_weierstrassP_eq (L : PeriodPair) (x : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ L.weierstrassP z = x := by
  classical
  by_contra hmiss
  have hne (z : ℂ) (hz : z ∉ L.lattice) : L.weierstrassP z - x ≠ 0 :=
    sub_ne_zero.mpr fun he ↦ hmiss ⟨z, hz, he⟩
  let h (z : ℂ) : ℂ := if z ∈ L.lattice then 0 else (L.weierstrassP z - x)⁻¹
  have hana (a : ℂ) : AnalyticAt ℂ h a := by
    by_cases ha : a ∈ L.lattice
    · -- Multiply numerator and denominator by the square vanishing at the pole.
      let p (z : ℂ) := (z - a) ^ 2
      let g (z : ℂ) := 1 + p z * (L.weierstrassPExcept a z - (1 / a ^ 2 + x))
      have hp : AnalyticAt ℂ p a := by dsimp [p]; fun_prop
      have hg : AnalyticAt ℂ g a := by
        have := L.analyticAt_weierstrassPExcept a
        dsimp [g]
        fun_prop
      have hga : g a ≠ 0 := by simp [g, p]
      refine (hp.fun_div hg hga).congr ?_
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds a] with z hz
      by_cases hza : z = a
      · subst z
        simp [h, p, ha]
      have hzL : z ∉ L.lattice := fun hzL ↦ hz ⟨hzL, hza⟩
      have hpz : p z ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hza)
      have hg_eq : g z = p z * (L.weierstrassP z - x) := by
        rw [← L.weierstrassPExcept_add ⟨a, ha⟩ z]
        change _ = p z * (L.weierstrassPExcept a z + (1 / p z - 1 / a ^ 2) - x)
        rw [mul_sub, mul_add, mul_sub, mul_one_div_cancel hpz]
        dsimp [g]
        ring
      simpa [h, hzL, hg_eq] using div_mul_cancel_left₀ hpz (L.weierstrassP z - x)
    · have hp : AnalyticAt ℂ L.weierstrassP a := L.analyticOnNhd_weierstrassP a ha
      refine ((hp.fun_sub analyticAt_const).fun_inv (hne a ha)).congr ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ha] with z (hz : z ∉ L.lattice)
      simp [h, hz]
  have hd : Differentiable ℂ h := fun a ↦ (hana a).differentiableAt
  have hperiod (z w : ℂ) (hw : w ∈ L.lattice) : h (z + w) = h z := by
    have hm : z + w ∈ L.lattice ↔ z ∈ L.lattice :=
      L.lattice.toAddSubgroup.add_mem_cancel_right (y := z) hw
    simp only [h, hm, L.weierstrassP_add_coe z ⟨w, hw⟩]
  have hc := IsZLattice.isCompact_range_of_periodic L.lattice h hd.continuous hperiod
  have he := hd.apply_eq_apply_of_bounded hc.isBounded (L.ω₁ / 2) 0
  exact (inv_ne_zero (hne _ L.ω₁_div_two_notMem_lattice))
    (by simpa [h, L.ω₁_div_two_notMem_lattice] using he)

end AbcDConjecture.EntireImages
