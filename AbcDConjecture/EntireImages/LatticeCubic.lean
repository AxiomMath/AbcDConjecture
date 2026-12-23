/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.EntireImages.Cubic
public import AbcDConjecture.EntireImages.FiniteValues
public import AbcDConjecture.EntireImages.LocalLift
import AbcDConjecture.Green.ProjectiveChart
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp.Elab
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Neighborhoods

/-! # The projectivized Weierstrass map, including its poles -/

public section

open Filter
open scoped Topology

namespace AbcDConjecture.EntireImages

private noncomputable def affineLift (L : PeriodPair) (u z : ℂ) : Fin 3 → ℂ :=
  ![u ^ 2 * L.weierstrassP z, u ^ 3 * L.derivWeierstrassP z, 1]

private noncomputable def scaledWeierstrassMap (L : PeriodPair) (u z : ℂ) :
    Projectivization ℂ (Fin 3 → ℂ) := by
  classical
  exact if z ∈ L.lattice then Projectivization.mk ℂ ![0, 1, 0] (by simp)
    else Projectivization.mk ℂ (affineLift L u z) (by simp [affineLift])

private lemma scaledWeierstrass_eq (L : PeriodPair) (u z : ℂ) (hz : z ∉ L.lattice) :
    (u ^ 3 * L.derivWeierstrassP z) ^ 2 =
      4 * (u ^ 2 * L.weierstrassP z) ^ 3 - (u ^ 4 * L.g₂) * (u ^ 2 * L.weierstrassP z) -
        u ^ 6 * L.g₃ := by
  calc
    _ = u ^ 6 * (L.derivWeierstrassP z) ^ 2 := by ring
    _ = _ := by rw [L.derivWeierstrassP_sq z hz]; ring

private lemma range_scaledWeierstrassMap (L : PeriodPair) (u : ℂ) (hu : u ≠ 0) :
    Set.range (scaledWeierstrassMap L u) = shortCubic (u ^ 4 * L.g₂) (u ^ 6 * L.g₃) := by
  ext p
  simp only [shortCubic, Set.mem_insert_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z ∈ L.lattice
    · exact Or.inl (by simp [scaledWeierstrassMap, hz])
    · exact Or.inr ⟨_, _, scaledWeierstrass_eq L u z hz,
        by simp [scaledWeierstrassMap, affineLift, hz]⟩
  · rintro (rfl | ⟨x, y, hxy, rfl⟩)
    · exact ⟨0, by simp [scaledWeierstrassMap]⟩
    · obtain ⟨z, hz, hz_val⟩ := exists_weierstrassP_eq L (x / u ^ 2)
      have hx : u ^ 2 * L.weierstrassP z = x := by
        rw [hz_val, mul_div_cancel₀ _ (pow_ne_zero _ hu)]
      have hy : (u ^ 3 * L.derivWeierstrassP z) ^ 2 = y ^ 2 := by
        rw [scaledWeierstrass_eq L u z hz, hx, hxy]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hy | hy
      · exact ⟨z, by simp [scaledWeierstrassMap, affineLift, hz, hx, hy]⟩
      · have hnz : -z ∉ L.lattice := fun h ↦ hz (by simpa using neg_mem h)
        exact ⟨-z, by simp [scaledWeierstrassMap, affineLift, hnz, hx, hy]⟩

/-- The lift obtained by multiplying the affine coordinates by `(z - a) ^ 3`
and canceling the principal parts at the lattice point `a`. -/
private noncomputable def poleLift (L : PeriodPair) (u a z : ℂ) : Fin 3 → ℂ :=
  ![u ^ 2 * ((z - a) + (z - a) ^ 3 * (L.weierstrassPExcept a z - 1 / a ^ 2)),
    u ^ 3 * (-2 + (z - a) ^ 3 * L.derivWeierstrassPExcept a z), (z - a) ^ 3]

private lemma smul_affineLift_eq_poleLift (L : PeriodPair) (u a z : ℂ) (ha : a ∈ L.lattice)
    (hz : z ≠ a) : (z - a) ^ 3 • affineLift L u z = poleLift L u a z := by
  have ht := sub_ne_zero.mpr hz
  have h₂ : (z - a) ^ 3 * (1 / (z - a) ^ 2) = z - a := by
    rw [show (z - a) ^ 3 = (z - a) * (z - a) ^ 2 by ring, mul_assoc,
      mul_one_div_cancel (pow_ne_zero _ ht), mul_one]
  have h₃ : (z - a) ^ 3 * (2 / (z - a) ^ 3) = 2 :=
    mul_div_cancel₀ _ (pow_ne_zero _ ht)
  funext i
  fin_cases i <;> simp only [affineLift, poleLift, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero', Matrix.cons_val_succ', mul_one]
  · calc
      _ = u ^ 2 * ((z - a) ^ 3 * (L.weierstrassPExcept a z - 1 / a ^ 2) +
            (z - a) ^ 3 * (1 / (z - a) ^ 2)) := by
        rw [← L.weierstrassPExcept_add ⟨a, ha⟩ z]
        ring
      _ = _ := by rw [h₂, add_comm]
  · calc
      _ = u ^ 3 * ((z - a) ^ 3 * L.derivWeierstrassPExcept a z -
            (z - a) ^ 3 * (2 / (z - a) ^ 3)) := by
        rw [← L.derivWeierstrassPExcept_sub ⟨a, ha⟩ z]
        ring
      _ = _ := by rw [h₃]; ring

private lemma holomorphic_scaledWeierstrassMap (L : PeriodPair) (u : ℂ) (hu : u ≠ 0) :
    Green.IsHolomorphicCurve (scaledWeierstrassMap L u) := by
  apply isHolomorphicCurve_of_local_lifts
  intro a
  by_cases ha : a ∈ L.lattice
  · refine ⟨poleLift L u a, ?_, ?_⟩
    · have hP := L.analyticAt_weierstrassPExcept a
      have hP' := L.analyticAt_derivWeierstrassPExcept a
      intro i
      fin_cases i <;> simp only [poleLift, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
        fun_prop
    · filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds a] with z hz
      by_cases hza : z = a
      · subst z
        have hv : poleLift L u a a ≠ 0 := by
          intro h
          have h₁ := congrFun h (1 : Fin 3)
          simp [poleLift, hu] at h₁
        refine ⟨hv, ?_⟩
        rw [scaledWeierstrassMap, ite_eq_left ha]
        symm
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        refine ⟨u ^ 3 * (-2), ?_⟩
        funext i
        fin_cases i <;> simp [poleLift, Pi.smul_apply, smul_eq_mul]
      · have hzL : z ∉ L.lattice := fun h ↦ hz ⟨h, hza⟩
        have hv : poleLift L u a z ≠ 0 := by
          intro h
          exact pow_ne_zero 3 (sub_ne_zero.mpr hza) (by simpa [poleLift] using congrFun h 2)
        refine ⟨hv, ?_⟩
        rw [scaledWeierstrassMap, ite_eq_right hzL]
        exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
          ⟨(z - a) ^ 3, smul_affineLift_eq_poleLift L u a z ha hza⟩).symm
  · refine ⟨affineLift L u, ?_, ?_⟩
    · have hP := L.analyticOnNhd_weierstrassP a ha
      have hP' := L.analyticOnNhd_derivWeierstrassP a ha
      intro i
      fin_cases i <;> simp only [affineLift, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
        fun_prop
    · filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ha] with z (hz : z ∉ L.lattice)
      exact ⟨by simp [affineLift], by simp [scaledWeierstrassMap, hz]⟩

/-- The projectivized Weierstrass function and derivative parametrize the full scaled cubic. -/
theorem exists_entire_latticeCubic (L : PeriodPair) (u : ℂ) (hu : u ≠ 0) :
    ∃ f : ℂ → Projectivization ℂ (Fin 3 → ℂ), Green.IsHolomorphicCurve f ∧
      Set.range f = shortCubic (u ^ 4 * L.g₂) (u ^ 6 * L.g₃) :=
  ⟨scaledWeierstrassMap L u, holomorphic_scaledWeierstrassMap L u hu,
    range_scaledWeierstrassMap L u hu⟩

end AbcDConjecture.EntireImages
