/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Data.Nat.Choose.Basic
import AbcDConjecture.Geometry.Threshold.BinaryTest
import AbcDConjecture.Geometry.Threshold.ExceptionalLocus
import AbcDConjecture.Geometry.Threshold.ModelComparison
import AbcDConjecture.Geometry.Threshold.NondegenerateResolution
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Exceptional.GeometricFacts
import AbcDConjecture.Vojta.Geometry.Numerical.GeometricThreshold
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Order.Bounds.Basic

/-! # Passing from geometric test varieties to the infimum of their slopes -/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Bounds on the actual geometric infimum, independent of the choice of a representative
of the coordinate line. -/
public theorem geometric_bounds (k : Type) [Field k]
    [CharZero k] (n : ℕ) (hn : 2 ≤ n) (H : (Proj (homogeneousSubmodule (Fin n) k)).Modules)
    (hH : Vojta.LineOf (referenceDivisor k n) H) :
    let τ := Vojta.slopeThreshold (projection k n) (coordinateBoundary k n) H
    1 / (n.choose 2 : ℝ) ≤ τ ∧ τ ≤ 1 / (2 * (n : ℝ) - 3) := by
  let π := projection k n
  let D := coordinateBoundary k n
  let πk := projection (AlgebraicClosure k) n
  let a := Spec.algebraMap k (AlgebraicClosure k)
  let p := Limits.pullback.fst π a
  let π' := Limits.pullback.snd π a
  obtain ⟨hp, hg, hdim, -, ho, hD, -, hample, hchange⟩ := model k n hn
  let : GeometricallyIntegral π := hg
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π := (Vojta.Comparison.projective_iff _).mp hp
  have hproper : D ≠ Set.univ := fun h ↦ ho (by change D ∪ _ = _; rw [h, Set.univ_union])
  obtain ⟨hpair, hExc⟩ := exception k n hn
  have valid := Vojta.Geometry.Numerical.tau_valid hp hD hproper hpair hH.1 (hample H hH) hdim
  have hExc' : p ⁻¹' Vojta.exceptionalLocus π D = Vojta.exceptionalUnion π' (p ⁻¹' D) :=
    Vojta.Comparison.preimage_exceptionalLocus_eq_exceptionalUnion hD hproper hpair
      (IsPullback.of_hasPullback π a)
  obtain ⟨q, sq, hqD, hqB, hqH⟩ := hchange (AlgebraicClosure k)
  constructor
  · apply valid.genuine_inf.2
    rintro _ ⟨S, hS, rfl⟩
    have lub := valid.genuine_sup S hS
    obtain ⟨Y, i, ht, V, f, hf, rfl⟩ := hS
    let j := i ≫ sq.isoPullback.inv
    have hjπ : j ≫ πk = i ≫ π' := by simp [j, πk, π', π, a]
    have hjq : j ≫ q = i ≫ p := by simp [j, p, π, a]
    have hval (y : Y) : q (j y) = p (i y) := congrArg (fun g : Y ⟶ _ ↦ g y) hjq
    have hjD : j ⁻¹' coordinateBoundary (AlgebraicClosure k) n = i ⁻¹' (p ⁻¹' D) := by
      rw [← hqD]
      ext y
      change q (j y) ∈ D ↔ p (i y) ∈ D
      rw [hval]
    have hjpos : Vojta.IsPositiveDimensionalSubvariety j := by
      let : IsClosedImmersion i := ht.1.2.1
      exact ⟨ht.1.1, inferInstanceAs (IsClosedImmersion (i ≫ sq.isoPullback.inv)), ht.1.2.2⟩
    have hjopen : ¬ Set.range j ⊆ coordinateBoundary (AlgebraicClosure k) n ∪
        subsumLocus (AlgebraicClosure k) n := by
      intro hc
      apply ht.2
      apply Set.eq_univ_of_forall
      intro y
      change i y ∈ Vojta.exceptionalUnion π' (p ⁻¹' D)
      rw [← hExc', Set.mem_preimage, hExc, ← hval]
      have hy := hc (Set.mem_range_self y)
      rwa [← hqD, ← hqB, ← Set.preimage_union, Set.mem_preimage] at hy
    have hjf : Vojta.Resolution (j ≫ πk) (j ⁻¹' coordinateBoundary (AlgebraicClosure k) n) f := by
      rwa [hjπ, hjD]
    obtain ⟨-, T, hT₀, hT, hsl⟩ := test_sections _ n hn _ (hqH H hH) j hjpos hjopen f hjf
    have hcomp : (f ≫ j) ≫ q = (f ≫ i) ≫ p := by simp only [Category.assoc, hjq]
    have e := (Scheme.Modules.pullbackComp (f ≫ j) q).app H ≪≫
      eqToIso (congrArg (fun g ↦ (Scheme.Modules.pullback g).obj H) hcomp) ≪≫
      ((Scheme.Modules.pullbackComp (f ≫ i) p).app H).symm
    have hnum := Vojta.Comparison.numClass_iso e
    simp only [Functor.comp_obj] at hnum
    have hsl' := hsl
    rw [hjπ, hjD] at hsl'
    change _ ∧ _ - _ • _ ∈ _ at hsl'
    rw [hnum] at hsl'
    exact (one_div_le_one_div_of_le (by exact_mod_cast hT₀ : (0 : ℝ) < T)
      (by exact_mod_cast hT)).trans (lub.1 hsl')
  · have hu := binary_test k n hn H hH
    have h := valid.genuine_inf.1 (Set.mem_image_of_mem sSup hu)
    exact h.trans ((valid.genuine_sup _ hu).2 fun _ hx ↦ hx.2)

end AbcDConjecture.Threshold
