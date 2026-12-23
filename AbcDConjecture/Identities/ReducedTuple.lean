/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Ideal.Span
import AbcDConjecture.Geometry.Plane.Descent.PolynomialTuple
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Unit-ideal representatives for the Lüroth step in the proof of Lemma 5.1 -/

public section

namespace AbcDConjecture.Identities

/-- A projective tuple has a polynomial representative generating the unit ideal, as used in the
proof of Lemma 5.1. Between such representatives the only possible factor of proportionality is
a nonzero constant. -/
theorem reduced_tuple (K ι : Type*) [Field K] [Finite ι] [Nonempty ι] :
    (∀ x : ι → RatFunc K, (∀ i, x i ≠ 0) →
      ∃ (p : ι → Polynomial K) (b : RatFunc K), b ≠ 0 ∧ Ideal.span (Set.range p) = ⊤ ∧
        ∀ i, algebraMap (Polynomial K) (RatFunc K) (p i) = b * x i) ∧
    (∀ (p q : ι → Polynomial K) (b : RatFunc K), Ideal.span (Set.range p) = ⊤ →
      Ideal.span (Set.range q) = ⊤ → b ≠ 0 →
      (∀ i, algebraMap (Polynomial K) (RatFunc K) (p i) =
        b * algebraMap (Polynomial K) (RatFunc K) (q i)) →
        ∃ c : K, c ≠ 0 ∧ b = algebraMap K (RatFunc K) c) := by
  classical
  let := Fintype.ofFinite ι
  let f := algebraMap (Polynomial K) (RatFunc K)
  constructor
  · intro x hx
    obtain ⟨v, b, hb, hv0, -, hv⟩ := Plane.rational_tuple_polynomials x hx
    let I := Ideal.span (Set.range v)
    let d := Submodule.IsPrincipal.generator I
    have hdiv (i : ι) : d ∣ v i :=
      (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self i))
    choose p hp using hdiv
    have hd : d ≠ 0 := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      intro h
      exact hv0 i (by rw [hp i, h, zero_mul])
    have hfd : f d ≠ 0 := RatFunc.algebraMap_ne_zero hd
    refine ⟨p, b / f d, div_ne_zero hb hfd, ?_, ?_⟩
    · have hdmem : d ∈ Ideal.span (Set.range v) := Submodule.IsPrincipal.generator_mem I
      obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hdmem
      apply (Ideal.eq_top_iff_one _).mpr
      refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨a, mul_left_cancel₀ hd ?_⟩
      calc
        d * (∑ i, a i * p i) = ∑ i, a i * v i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hp i, mul_left_comm]
        _ = d := ha
        _ = d * 1 := (mul_one d).symm
    · intro i
      apply mul_left_cancel₀ hfd
      calc
        f d * f (p i) = f (v i) := by rw [hp i, map_mul]
        _ = b * x i := hv i
        _ = f d * (b / f d * x i) := by
          rw [← mul_assoc, mul_comm (f d) (b / f d), div_mul_cancel₀ _ hfd]
  · intro p q b hp hq hb h
    have scale_polynomial (r s : ι → Polynomial K) (t : RatFunc K)
        (hs : Ideal.span (Set.range s) = ⊤) (hrs : ∀ i, f (r i) = t * f (s i)) :
        ∃ a, f a = t := by
      obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hs)
      refine ⟨∑ i, u i * r i, ?_⟩
      calc
        f (∑ i, u i * r i) = ∑ i, t * f (u i * s i) := by
          simp only [map_sum, map_mul, hrs, mul_left_comm]
        _ = t * f (∑ i, u i * s i) := by rw [map_sum, Finset.mul_sum]
        _ = t := by rw [hu, map_one, mul_one]
    obtain ⟨a, ha⟩ := scale_polynomial p q b hq h
    obtain ⟨a', ha'⟩ := scale_polynomial q p b⁻¹ hp (fun i ↦ by
      rw [h i, ← mul_assoc, inv_mul_cancel₀ hb, one_mul])
    have hau : IsUnit a := isUnit_of_dvd_one ⟨a', RatFunc.algebraMap_injective K (by
      rw [map_one, map_mul, ha, ha', mul_inv_cancel₀ hb])⟩
    obtain ⟨c, hc, hca⟩ := Polynomial.isUnit_iff.mp hau
    refine ⟨c, hc.ne_zero, ?_⟩
    calc
      b = f (Polynomial.C c) := by rw [hca, ha]
      _ = algebraMap K (RatFunc K) c := by
        rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]

end AbcDConjecture.Identities
