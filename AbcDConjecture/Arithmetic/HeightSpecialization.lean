/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Vojta.Unbounded.HigherAbc.HeightInequality
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.RationalWeights
import all AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.RamificationMean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # Specializing the sharp higher abc bound to primitive integer relations -/

public section

open scoped BigOperators
open MvPolynomial UniqueFactorizationMonoid NumberField

namespace AbcDConjecture

open Vojta.Unbounded (SharpHigherAbc charge_self cost ratioField
  tupleHeight_intCast_eq_log_sup_natAbs radical_intCast_eq_log_radical)

/-- The sharp higher abc bound over number fields gives the integer bound after specializing to
`ℚ` and rotating the coordinates so the exceptional polynomial omits `x₀`. -/
theorem nterms_of_sharpHigherAbc (hsharp : SharpHigherAbc) (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ (P : MvPolynomial (Fin n) ℚ) (C : ℝ), P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧ ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
        eval (fun i ↦ (x i.succ : ℚ)) P ≠ 0 →
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
          C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (1 + ε) := by
  obtain ⟨P, hP, hhom, hP₂, hbound⟩ := hsharp n hn ε hε.1 1 le_rfl
  obtain ⟨C, hC⟩ := hbound 1 zero_lt_one
  refine ⟨P, Real.exp C, hP, hhom, hP₂, ?_⟩
  intro x hrel heval
  unfold IsPrimitiveRelation at hrel
  obtain ⟨hx, hsum, hgcd⟩ := hrel
  let e := finRotate (n + 1)
  let y := x ∘ e
  let a : Fin (n + 1) → ℚ := fun i ↦ y i
  have himage : Finset.univ.image e = Finset.univ :=
    Finset.image_univ_of_surjective e.surjective
  have hy (i) : y i ≠ 0 := hx (e i) (Finset.mem_univ _)
  have hgcd' : Finset.univ.gcd y = 1 := by
    change Finset.univ.gcd (x ∘ e) = 1
    rw [← Finset.gcd_image, himage, hgcd]
  have hasum : ∑ i, a i = 0 := by
    change ∑ i, (x (e i) : ℚ) = 0
    rw [Equiv.sum_comp e (fun j ↦ (x j : ℚ))]
    exact_mod_cast hsum
  have hev : MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 := by
    have hcoords : a ∘ Fin.castSucc = fun i ↦ (x i.succ : ℚ) := by
      funext i
      have hei : e i.castSucc = i.succ :=
        Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last i))
      change (x (e i.castSucc) : ℚ) = _
      rw [hei]
    rwa [hcoords, MvPolynomial.aeval_eq_eval]
  have hdegree : Module.finrank ℚ (ratioField ℚ a) ≤ 1 := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective
      (f := (ratioField ℚ a).val.toLinearMap) Subtype.val_injective
  have hh := hC ℚ ℚ a hasum (fun i ↦ Int.cast_ne_zero.mpr (hy i)) hev hdegree
  have hcost : cost 1 ℚ = 1 := by simp [cost, NumberField.rootDiscr_rat]
  have hsup : (Finset.univ.sup fun i ↦ (y i).natAbs) =
      Finset.univ.sup fun i ↦ (x i).natAbs := by
    change Finset.univ.sup ((fun i ↦ (x i).natAbs) ∘ e) = _
    rw [← Finset.sup_image, himage]
  have hprod : (∏ i, (y i).natAbs) = ∏ i, (x i).natAbs :=
    Equiv.prod_comp e (fun i ↦ (x i).natAbs)
  rw [charge_self ℚ, add_zero, hcost, mul_one,
    tupleHeight_intCast_eq_log_sup_natAbs y hgcd', radical_intCast_eq_log_radical y hy hgcd',
    hsup, hprod] at hh
  have hH : 0 < (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
    exact (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hx 0 (Finset.mem_univ _)))).trans_le
      (Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ (0 : Fin (n + 1))))
  have hR : 0 < (radical (∏ i, (x i).natAbs) : ℕ) := Nat.pos_of_ne_zero radical_ne_zero
  have hexp := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (by exact_mod_cast hH), Real.exp_add, mul_comm (1 + ε),
    Real.exp_mul, Real.exp_log (by exact_mod_cast hR)] at hexp
  simpa only [mul_comm _ (Real.exp C)] using hexp

end AbcDConjecture
