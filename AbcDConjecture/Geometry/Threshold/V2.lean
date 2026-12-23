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
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Geometry.General
import AbcDConjecture.Geometry.Threshold.ExceptionalLocus
import AbcDConjecture.Geometry.Threshold.Exponentiate
import AbcDConjecture.Geometry.Threshold.IntegralModel
import AbcDConjecture.Geometry.Threshold.ModelComparison
import AbcDConjecture.Geometry.Threshold.NondegenerateResolution
import AbcDConjecture.Geometry.Threshold.V2Ruling
import AbcDConjecture.Vojta.HeightBoundOnOpen
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The geometric open and all exponents above the reciprocal threshold -/

open AlgebraicGeometry CategoryTheory MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra Vojta.FieldOfDefinition.num

/-- Apply the open height theorem at the actual reciprocal slope, before using either bound
on the infimum. In particular the counting model and additive constant do not depend on `x`. -/
private theorem integral_bound_at (n : ℕ) (hn : 2 ≤ n)
    (H : (Proj (homogeneousSubmodule (Fin n) ℚ)).Modules)
    (hH : Vojta.LineOf (referenceDivisor ℚ n) H) (e : ℝ) (he : 0 < e)
    (hc : 1 / e < Vojta.slopeThreshold (projection ℚ n) (coordinateBoundary ℚ n) H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin (n + 1) → ℤ,
      IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
          C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ e := by
  classical
  let π := projection ℚ n
  let D := coordinateBoundary ℚ n
  obtain ⟨hproj, hgeom, hdim, -, hproper, hclosed, -, hample, -⟩ := model ℚ n hn
  let : GeometricallyIntegral π := hgeom
  have hD : D ≠ Set.univ := fun hd ↦ hproper (by change D ∪ _ = _; rw [hd, Set.univ_union])
  obtain ⟨hpair, hExc⟩ := exception ℚ n hn
  obtain ⟨M, h, hWeil, hmodel⟩ := integral_model n hn H hH
  obtain ⟨b, hb⟩ := Vojta.height_bound_on_open _ π hproj hdim D hclosed hD hpair H hH.1
    (hample H hH) M 1 le_rfl (1 / e) (one_div_pos.mpr he) hc h hWeil
  refine ⟨Real.exp (e * b), Real.exp_pos _, fun x hx hsub ↦ ?_⟩
  obtain ⟨p, P, -, hgood, hdeg, hdisc, hh, hcount⟩ := hmodel x hx hsub
  have hgood' : p.val (IsLocalRing.closedPoint _) ∉ Vojta.exceptionalLocus π D := by rwa [hExc]
  have hlog := hb p P hgood' hdeg.le
  rw [hdisc, zero_add, hh, hcount] at hlog
  have hhpos : 0 < (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) :=
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hx.1 0 (Finset.mem_univ _)))).trans_le
      (Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ (0 : Fin (n + 1))))
  have hrpos : 0 < (radical (∏ i, (x i).natAbs) : ℕ) := Nat.pos_of_ne_zero radical_ne_zero
  exact exponentiate (by exact_mod_cast hhpos) (by exact_mod_cast hrpos) he hlog

/-- Theorem 4.1. Outside the coordinate boundary the subsum locus is ruled by lines
which are not of log general type. Every test off that locus has big log canonical bundle.
The height bound holds at every exponent strictly above the reciprocal threshold. -/
public theorem zeroSum_threshold_and_all_radical_bounds
    (n : ℕ) (hn : 2 ≤ n) :
    let K := AlgebraicClosure ℚ
    let A := homogeneousSubmodule (Fin n) K
    let B := homogeneousSubmodule (Fin 2) K
    let D := coordinateBoundary K n
    let π := projection K n
    let τ := Vojta.slopeThreshold (projection ℚ n) (coordinateBoundary ℚ n)
    let bound := fun e : ℝ ↦ ∃ C : ℝ, 0 < C ∧ ∀ x : Fin (n + 1) → ℤ,
      IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
        (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
          C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ e
    (∀ {Y V : Scheme.{0}} (i : Y ⟶ Proj A), Vojta.IsPositiveDimensionalSubvariety i →
      ¬ Set.range i ⊆ D ∪ subsumLocus K n → ∀ f : V ⟶ Y,
      Vojta.Resolution (i ≫ π) (i ⁻¹' D) f →
      Vojta.Big (f ≫ i ≫ π) (Vojta.logK (i ≫ π) (i ⁻¹' D) f)) ∧
    (∀ x : Proj A, IsClosed {x} → x ∈ subsumLocus K n → x ∉ D →
      ∃ (φ : A →+*ᵍ B) (hφ : HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map φ),
        let f := Proj.map φ hφ
        Function.Surjective φ ∧ (∀ a : K, φ (C a) = C a) ∧ IsClosedImmersion f ∧
          f ≫ π = projection K 2 ∧ x ∈ Set.range f ∧ ¬ Vojta.GeneralType (f ≫ π) (f ⁻¹' D)) ∧
    (∃ H, Vojta.LineOf (referenceDivisor ℚ n) H) ∧
    (∀ H, Vojta.LineOf (referenceDivisor ℚ n) H →
      1 / (n.choose 2 : ℝ) ≤ τ H ∧ τ H ≤ 1 / (2 * (n : ℝ) - 3) ∧
      ∀ e : ℝ, 1 / τ H < e → bound e) ∧
    ∀ ε : ℝ, 0 < ε → bound ((n.choose 2 : ℝ) + ε) := by
  intro K A B D π τ bound
  obtain ⟨-, hline, hbds, -⟩ := zeroSum_exceptionalLocus_threshold_and_radical_bound n hn
  have hN : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  refine ⟨?_, ?_, hline, ?_, ?_⟩
  · intro Y V i hi hgood f hf
    obtain ⟨-, -, -, -, -, -, ⟨H, hH⟩, -⟩ := model K n hn
    exact (test_sections K n hn H hH i hi hgood f hf).1
  · intro x hx hB hD
    obtain ⟨φ, hφ, hsur, hcoeff, hf, hbase, hpt, -, hbad⟩ :=
      exists_subsum_linear_witness K n hn x hx hB hD
    exact ⟨φ, hφ, hsur, hcoeff, hf, hbase, hpt, hbad⟩
  · intro H hH
    obtain ⟨hlo, hup⟩ := hbds H hH
    refine ⟨hlo, hup, fun e he ↦ ?_⟩
    have ht : 0 < τ H := (one_div_pos.mpr hN).trans_le hlo
    have he₀ := (one_div_pos.mpr ht).trans he
    apply integral_bound_at n hn H hH e he₀
    simpa only [one_div_one_div] using one_div_lt_one_div_of_lt (one_div_pos.mpr ht) he
  · intro ε hε
    obtain ⟨H, hH⟩ := hline
    apply integral_bound_at n hn H hH _ (add_pos hN hε)
    exact (one_div_lt_one_div_of_lt hN (lt_add_of_pos_right _ hε)).trans_le (hbds H hH).1

end AbcDConjecture.Threshold
