/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Int.LeastGreatest
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Weak Riemann–Roch

Powers of a transcendental parameter multiplied by a field basis give a sequence of divisors
with bounded deficiency and increasing section dimensions. Monotonicity and invariance under
adding principal divisors give a global bound, attained at the genus. Every divisor of
sufficiently high degree attains this bound. The divisor theory provides a parameter of
positive pole degree, so this step does not require the ground field to be algebraically
closed in addition to the divisor theory assumptions.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.FunctionField

open IntermediateField Module
open scoped BigOperators

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-- Powers of a transcendental element are the injective image of the monomial basis. -/
private theorem lin_pow {x : F} (hx : Transcendental k x) :
    LinearIndependent k (fun n : ℕ ↦ x ^ n) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using h

variable [DivisorTheory.{u, v} k] [IsCurve k F]

/-- A function of positive degree has a pole, whereas algebraic functions are integral over
and hence regular in each valuation ring. -/
private theorem transcendental_of_fdeg_pos {x : F} (hx : 0 < fdeg (k := k) x) :
    Transcendental k x := by
  have hdeg : 0 < deg (poles (k := k) x) := by
    rw [deg_poles]
    exact_mod_cast hx
  obtain ⟨P, hp⟩ := exists_coeff_pos hdeg
  intro halg
  have hint : IsIntegral P.O x := halg.isIntegral.tower_top
  exact (poles_apply_pos.mp hp).not_ge (P.reg_of_isIntegral le_rfl hint)

/-- A fixed divisor accounts for the poles of a field basis, while the additional allowance
for the parameter supplies linearly many independent sections. -/
private theorem sequence {x : F} [Module.Finite k⟮x⟯ F] (hx : Nonconstant k x)
    (ht : Transcendental k x) :
    ∃ D : Divisor k F, ∀ n : ℕ, n * fdeg (k := k) x ≤ ell (n • poles x + D) := by
  let d := finrank k⟮x⟯ F
  let b : Basis (Fin d) k⟮x⟯ F := finBasis k⟮x⟯ F
  let D := ∑ j, poles (k := k) (b j)
  refine ⟨D, fun n ↦ ?_⟩
  let y : k⟮x⟯ := ⟨x, mem_adjoin_simple_self k x⟩
  have hy : Transcendental k y := (transcendental_algebraMap_iff k⟮x⟯.val.injective).mp ht
  let a (i : Fin n) := y ^ (i : ℕ)
  have ha : LinearIndependent k a := (lin_pow hy).comp _ Fin.val_injective
  let S := space (n • poles x + D)
  have hmem (i : Fin n) (j : Fin d) : a i • b j ∈ S := by
    unfold S
    rw [Algebra.smul_def]
    unfold a
    rw [map_pow]
    apply mul_mem_space
    · change x ^ (i : ℕ) ∈ space (n • poles (k := k) x)
      rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow]
      exact nsmul_le_nsmul_left (poles_nonneg _) i.isLt.le
    · have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ poles_nonneg _
      rw [mem_space_poles hD]
      exact Finset.single_le_sum (fun j _ ↦ poles_nonneg (b j)) (Finset.mem_univ j)
  let s (ij : Fin n × Fin d) : S := ⟨_, hmem ij.1 ij.2⟩
  have hs : LinearIndependent k s :=
    .of_comp S.subtype (linearIndependent_smul ha b.linearIndependent)
  rw [hx.fdeg_eq]
  simpa only [Fintype.card_prod, d, S, ell, Fintype.card_fin] using hs.fintype_card_le_finrank

/-- The deficiency whose maximum is the genus. -/
private def defect (D : Divisor k F) : ℤ := deg D + 1 - ell D

/-- Enlarging a divisor cannot decrease its deficiency. -/
private theorem mono : Monotone (defect (k := k) (F := F)) := by
  intro D E h
  have := deficiency_mono h
  unfold defect
  omega

/-- The same comparison holds when the difference has a nonzero section. -/
private theorem defect_le {D E : Divisor k F} (h : 0 < ell (E - D)) :
    defect D ≤ defect E := by
  obtain ⟨x, -, hx⟩ := ell_pos_iff_effective.mp h
  rw [← add_sub_assoc, sub_nonneg] at hx
  simpa only [defect, ell_divs_add, map_add, deg_divs, zero_add] using mono hx

variable (F)

/-- The deficiency is bounded above uniformly over all divisors of a curve function field. -/
private theorem bounded : ∃ c : ℤ, ∀ D : Divisor k F, defect D ≤ c := by
  obtain ⟨x, hx, hfin⟩ := IsCurve.exists_nonconstant_finite (k := k) (F := F)
  have hdeg : 0 < fdeg (k := k) x := by
    rw [hx.fdeg_eq]
    exact finrank_pos
  obtain ⟨G, hG⟩ := sequence hx (transcendental_of_fdeg_pos hdeg)
  refine ⟨deg G + 1, fun D ↦ (mono (show D ≤ D ⊔ 0 from le_sup_left)).trans ?_⟩
  let H := D ⊔ 0
  obtain ⟨n, hn⟩ := exists_nat_gt (deg H)
  let E := n • poles x + G
  have hE : (n : ℤ) * fdeg (k := k) x ≤ (ell E : ℤ) := by exact_mod_cast hG n
  have hEH : 0 < ell (E - H) := by
    have := deficiency_mono (sub_le_self E (show 0 ≤ H from le_sup_right))
    rw [map_sub] at this
    have : (n : ℤ) ≤ n * (fdeg (k := k) x : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ hdeg
    omega
  refine (defect_le hEH).trans ?_
  have : deg E = (n : ℤ) * fdeg (k := k) x + deg G := by
    rw [show E = _ + _ from rfl, map_add, map_nsmul, deg_poles, nsmul_eq_mul]
  unfold defect
  omega

/-- The maximum deficiency exists and is exactly the genus. -/
private theorem attained : (∃ D : Divisor k F, defect D = genus k F) ∧
    (∀ D : Divisor k F, defect D ≤ genus k F) := by
  obtain ⟨c, hc⟩ := bounded (k := k) F
  obtain ⟨_, ⟨D, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z ↦ ∃ E : Divisor k F, defect E = z)
    ⟨c, by rintro _ ⟨E, rfl⟩; exact hc E⟩ ⟨_, 0, rfl⟩
  have hmax (E : Divisor k F) := hm _ ⟨E, rfl⟩
  have h (E : Divisor k F) := Int.toNat_le_toNat (hmax E)
  have hg : genus k F = (defect D).toNat := by
    change (⨆ E : Divisor k F, (defect E).toNat) = _
    exact le_antisymm (ciSup_le h)
      (le_ciSup ⟨_, by rintro _ ⟨E, rfl⟩; exact h E⟩ D)
  have h0 : 0 ≤ defect D := by simpa [defect] using hmax 0
  rw [hg, Int.toNat_of_nonneg h0]
  exact ⟨⟨D, rfl⟩, hmax⟩

/-- Every sufficiently high degree divisor attains the maximum deficiency. -/
private theorem high :
    ∃ n : ℤ, ∀ E : Divisor k F, n ≤ deg E →
      (ell E : ℤ) = deg E + 1 - genus k F := by
  obtain ⟨⟨D, hD⟩, hmax⟩ := attained (k := k) F
  refine ⟨genus k F + deg D, fun E hE ↦ ?_⟩
  have h : 0 < ell (E - D) := by
    have := hmax (E - D)
    rw [defect, map_sub] at this
    omega
  have he := le_antisymm (hmax E) (hD.ge.trans (defect_le h))
  unfold defect at he
  omega

/-- The staged divisor theory implies the weak Riemann–Roch lower bound and equality in
sufficiently high degree. -/
public theorem weakRR : RiemannRochBounds.{u, v} k where
  toDivisorTheory := inferInstance
  rr_lower {L} _ _ _ D := by
    have := (attained (k := k) L).2 D
    unfold defect at this
    omega
  rr_high L _ _ _ := high (k := k) L

end AbcDConjecture.Vojta.Unbounded.Four.FunctionField
