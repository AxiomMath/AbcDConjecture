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
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Geometry.Threshold.ExceptionalLocus
import AbcDConjecture.Geometry.Threshold.Exponentiate
import AbcDConjecture.Geometry.Threshold.IntegralModel
import AbcDConjecture.Geometry.Threshold.ModelComparison
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The radical upper bound for primitive zero sums -/

open AlgebraicGeometry MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra Vojta.FieldOfDefinition.num

/-- A threshold of at least `1 / (n.choose 2)` and Input C give the radical bound with
exponent `n.choose 2 + ε` for primitive integer relations without vanishing proper subsums. -/
public theorem integral_bound (hC : Vojta.HeightBoundOnOpen) (n : ℕ) (hn : 2 ≤ n)
    (H : (Proj (homogeneousSubmodule (Fin n) ℚ)).Modules)
    (hH : Vojta.LineOf (referenceDivisor ℚ n) H)
    (hτ : 1 / (n.choose 2 : ℝ) ≤
      Vojta.slopeThreshold (projection ℚ n) (coordinateBoundary ℚ n) H)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ x : Fin (n + 1) → ℤ,
      IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
          C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ ((n.choose 2 : ℝ) + ε) := by
  classical
  let π := projection ℚ n
  let D := coordinateBoundary ℚ n
  obtain ⟨hproj, hgeom, hdim, -, hproper, hclosed, -, hample, -⟩ := model ℚ n hn
  let : GeometricallyIntegral π := hgeom
  have hD : D ≠ Set.univ := fun hd ↦ hproper (by change D ∪ _ = _; rw [hd, Set.univ_union])
  obtain ⟨hpair, hExc⟩ := exception ℚ n hn
  obtain ⟨M, h, hWeil, hmodel⟩ := integral_model n hn H hH
  let e := (n.choose 2 : ℝ) + ε
  have hN : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have he : 0 < e := add_pos hN hε
  have hlt : 1 / e < Vojta.slopeThreshold π D H :=
    (one_div_lt_one_div_of_lt hN (lt_add_of_pos_right _ hε)).trans_le hτ
  obtain ⟨b, hb⟩ := hC _ π hproj hdim D hclosed hD hpair H hH.1
    (hample H hH) M 1 le_rfl (1 / e) (one_div_pos.mpr he) hlt h hWeil
  refine ⟨Real.exp (e * b), Real.exp_pos _, fun x hx hsub ↦ ?_⟩
  obtain ⟨p, P, -, hgood, hdeg, hdisc, hh, hc⟩ := hmodel x hx hsub
  have hgood' : p.val (IsLocalRing.closedPoint _) ∉ Vojta.exceptionalLocus π D := by
    rwa [hExc]
  have hlog := hb p P hgood' hdeg.le
  rw [hdisc, zero_add, hh, hc] at hlog
  have hHpos : 0 < (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) :=
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hx.1 0 (Finset.mem_univ _)))).trans_le
      (Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ (0 : Fin (n + 1))))
  have hRpos : 0 < (radical (∏ i, (x i).natAbs) : ℕ) := Nat.pos_of_ne_zero radical_ne_zero
  exact exponentiate (by exact_mod_cast hHpos) (by exact_mod_cast hRpos) he hlog

end AbcDConjecture.Threshold
