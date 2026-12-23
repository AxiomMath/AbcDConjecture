/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Galois
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.RationalWeights
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Vojta.Unbounded.RadicalExtension
import AbcDConjecture.Vojta.Unbounded.RadicalProperties

/-! # Arithmetic weights of the rational four-term chart -/

public section

namespace AbcDConjecture.Arithmetic

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight projectiveHeight_map)
open AbcDConjecture.Vojta.Unbounded
open AbcDConjecture.Vojta.Unbounded.Four (coords rad rad_eq)

/-- Normalizing primitive integer coordinates by the first coordinate preserves the projective
height and bounds the chart radical over the rational subfield by the integer radical. -/
theorem fourTerm_chart_weights (x : Fin 4 → ℤ) (hx : ∀ i, x i ≠ 0)
    (hgcd : Finset.univ.gcd x = 1) (y : Fin 2 → qbar)
    (hy : ∀ i, coords y i = algebraMap ℚ qbar ((x 0 : ℚ)⁻¹ * x i)) :
    (∀ i, coords y i ∈ (⊥ : IntermediateField ℚ qbar)) ∧
    projectiveHeight (coords y) = Real.log (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ∧
    rad ⊥ (coords y) ≤ Real.log (UniqueFactorizationMonoid.radical (∏ i, (x i).natAbs) : ℕ) := by
  let E : IntermediateField ℚ qbar := ⊥
  let a : Fin 4 → ℚ := fun i ↦ x i
  let t : ℚ := (x 0 : ℚ)⁻¹
  have ha (i : Fin 4) : a i ≠ 0 := Int.cast_ne_zero.mpr (hx i)
  have ht : t ≠ 0 := inv_ne_zero (ha 0)
  have hmem (i : Fin 4) : coords y i ∈ E := by
    rw [hy i]
    exact E.algebraMap_mem _
  refine ⟨hmem, ?_, ?_⟩
  · have hcoords : coords y = fun i ↦ algebraMap ℚ qbar ((t • a) i) := funext hy
    rw [hcoords, projectiveHeight_map, ← tupleHeight_eq, tupleHeight_smul a ht]
    exact tupleHeight_intCast_eq_log_sup_natAbs x hgcd
  · have hlift : (fun i ↦ (⟨coords y i, hmem i⟩ : E)) =
        fun i ↦ algebraMap ℚ E ((t • a) i) := by
      funext i
      exact Subtype.ext (hy i)
    rw [rad_eq hmem, hlift]
    calc
      _ ≤ radical (t • a) := radical_map_le (algebraMap ℚ E) (fun i ↦ mul_ne_zero ht (ha i))
      _ = radical a := radical_smul a ht
      _ = _ := radical_intCast_eq_log_radical x hx hgcd

end AbcDConjecture.Arithmetic
