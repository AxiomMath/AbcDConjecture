/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.Definitions
public import AbcDConjecture.Identities.RootCount
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Defs
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.SimpleRing.Basic

/-! # Admissibility and degree under coefficient extension for the proof of Lemma 5.1 -/

public section

namespace AbcDConjecture.Identities

open Polynomial
open scoped BigOperators

/-- The unit ideal condition gives geometric base-point freeness after every field extension, as
used in the proof of Lemma 5.1. -/
theorem IsIdentity.extension {k L ι : Type*} [Field k] [Field L] [Algebra k L] [Fintype ι]
    [Nonempty ι] {f : ι → Polynomial k} (hf : IsIdentity f) :
    IsNonconstantPolynomialRelation (fun i ↦ (f i).map (algebraMap k L)) ∧
      maxCoordinateDegree (fun i ↦ (f i).map (algebraMap k L)) = maxCoordinateDegree f ∧
      0 < maxCoordinateDegree f := by
  have hinj : Function.Injective (algebraMap k L) := (algebraMap k L).injective
  have hdegree (i : ι) : ((f i).map (algebraMap k L)).natDegree = (f i).natDegree :=
    natDegree_map_eq_of_injective hinj (f i)
  have hnotconstant (h : ∀ i, (f i).natDegree ≤ 0) : False := by
    apply hf.not_proportional
    refine ⟨1, fun i ↦ ⟨(f i).coeff 0, ?_⟩⟩
    simpa only [mul_one] using eq_C_of_natDegree_le_zero (h i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    ((Ideal.eq_top_iff_one _).mp hf.span_eq_top)
  have hbezout : ∑ i, (a i).map (algebraMap k L) * (f i).map (algebraMap k L) = 1 := by
    simpa only [map_sum, map_mul, map_one, coe_mapRingHom] using
      congrArg (mapRingHom (algebraMap k L)) ha
  refine ⟨⟨fun i ↦ (Polynomial.map_ne_zero_iff hinj).mpr (hf.ne_zero i), ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [map_sum, map_zero, coe_mapRingHom] using
      congrArg (mapRingHom (algebraMap k L)) hf.sum_eq_zero
  · intro x
    by_contra! hx
    have heval := congrArg (evalRingHom x) hbezout
    simp only [map_sum, map_mul, map_one, coe_evalRingHom, hx, mul_zero,
      Finset.sum_const_zero, zero_ne_one] at heval
  · rintro ⟨u, hu⟩
    choose c hc using hu
    change ∀ i, (f i).map (algebraMap k L) = C (c i) * u at hc
    have hdvd : u ∣ (1 : Polynomial L) := by
      refine ⟨∑ i, (a i).map (algebraMap k L) * C (c i), ?_⟩
      rw [mul_comm u, Finset.sum_mul]
      simpa only [hc, mul_assoc] using hbezout.symm
    have hu0 : u.natDegree ≤ 0 := by
      simpa only [natDegree_one] using natDegree_le_of_dvd hdvd one_ne_zero
    apply hnotconstant
    intro i
    rw [← hdegree i, hc]
    exact (natDegree_C_mul_le (c i) u).trans hu0
  · simp only [maxCoordinateDegree, hdegree]
  · by_contra! h
    exact hnotconstant (fun i ↦
      (Finset.le_sup (f := fun j ↦ (f j).natDegree) (Finset.mem_univ i)).trans h)

end AbcDConjecture.Identities
