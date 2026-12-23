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
public import AbcDConjecture.Arithmetic.Forced
import AbcDConjecture.ABC.Curve.HomogeneousEvaluation
import AbcDConjecture.Identities.IdentityExtension
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Localization.Integral

/-! # Proposition 4.1(2) for rational polynomial coefficients -/

public section

namespace AbcDConjecture.Identities

open Polynomial UniqueFactorizationMonoid

/-- A finite rational polynomial tuple admits a single nonzero integer denominator. -/
private theorem clear_denominators {ι : Type*} [Finite ι] (f : ι → Polynomial ℚ) :
    ∃ (x : ι → Polynomial ℤ) (b : ℤ), b ≠ 0 ∧
      ∀ i, (x i).map (Int.castRingHom ℚ) = C (b : ℚ) * f i := by
  classical
  let := Fintype.ofFinite ι
  let a (i : ι) := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (f i)
  have ha (i : ι) : ∃ b : ℤ, b ≠ 0 ∧ (a i).map (Int.castRingHom ℚ) = C (b : ℚ) * f i := by
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (f i)
    refine ⟨b, nonZeroDivisors.coe_ne_zero ⟨b, hb⟩, ?_⟩
    change _ = (b : ℤ) • f i at h
    simpa only [a, Algebra.smul_def, Polynomial.algebraMap_apply, algebraMap_int_eq,
      Int.coe_castRingHom] using h
  choose b hb he using ha
  let B := ∏ i, b i
  have hd (i : ι) : b i ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose d hd using hd
  refine ⟨fun i ↦ C (d i) * a i, B, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hb i), ?_⟩
  intro i
  rw [Polynomial.map_mul, he, Polynomial.map_C, ← mul_assoc, ← Polynomial.C_mul, hd i,
    Int.cast_mul, Int.coe_castRingHom, mul_comm ((d i : ℤ) : ℚ)]

/-- The rational-coefficient version of Proposition 4.1(2): any exceptional equation for the
height bound vanishes identically on a rational polynomial identity above the strict slope. -/
theorem forced_rational (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (P : MvPolynomial (Fin n) ℚ) (hP : P ≠ 0) (hhom : P.IsHomogeneous P.totalDegree)
    (hbound : ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
      MvPolynomial.eval (fun i ↦ (x i.succ : ℚ)) P ≠ 0 →
      (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (1 + ε))
    (f : Fin (n + 1) → Polynomial ℚ) (hf : IsIdentity f)
    (hs : (1 + ε) * ((geometricRootCount (fun i ↦
      (f i).map (algebraMap ℚ (AlgebraicClosure ℚ))) : ℝ) - 2) < maxCoordinateDegree f) :
    MvPolynomial.aeval (fun i : Fin n ↦ f i.succ) P = 0 := by
  classical
  obtain ⟨x, b, hb, hx⟩ := clear_denominators f
  let K := AlgebraicClosure ℚ
  let y (i : Fin (n + 1)) := (f i).map (algebraMap ℚ K)
  let z (i : Fin (n + 1)) := (x i).map (Int.castRingHom K)
  have hy : IsNonconstantPolynomialRelation y := (hf.extension (L := K)).1
  have hbK : (b : K) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hz : z = fun i ↦ C (b : K) * y i := by
    funext i
    have he := congrArg (Polynomial.map (algebraMap ℚ K)) (hx i)
    rw [Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, map_intCast,
      RingHom.eq_intCast' ((algebraMap ℚ K).comp (Int.castRingHom ℚ))] at he
    exact he
  have hrel : IsNonconstantPolynomialRelation z := by
    rw [hz]
    obtain ⟨hne, hsum, hroot, hprop⟩ := hy
    refine ⟨fun i ↦ mul_ne_zero (C_ne_zero.mpr hbK) (hne i), ?_, ?_, ?_⟩
    · simp only [← Finset.mul_sum, hsum, mul_zero]
    · intro t
      obtain ⟨i, hi⟩ := hroot t
      exact ⟨i, by simpa only [Polynomial.eval_mul, Polynomial.eval_C] using mul_ne_zero hbK hi⟩
    · rintro ⟨p, hp⟩
      apply hprop
      refine ⟨p, fun i ↦ ?_⟩
      obtain ⟨c, hc⟩ := hp i
      refine ⟨(b : K)⁻¹ * c, ?_⟩
      simpa only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hbK, map_one, one_mul]
        using congrArg (fun q : Polynomial K ↦ C ((b : K)⁻¹) * q) hc
  have hdeg : maxCoordinateDegree x = maxCoordinateDegree f := by
    unfold maxCoordinateDegree
    congr 1
    funext i
    calc
      _ = ((x i).map (Int.castRingHom ℚ)).natDegree :=
        (Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _).symm
      _ = _ := by rw [hx i, Polynomial.natDegree_C_mul hbQ]
  have hprod : (∏ i, C (b : K) * y i) = C (∏ _ : Fin (n + 1), (b : K)) * ∏ i, y i := by
    rw [Finset.prod_mul_distrib, map_prod]
  have hroots : geometricRootCount z = geometricRootCount y := by
    rw [hz]
    have hD : maxCoordinateDegree (fun i ↦ C (b : K) * y i) = maxCoordinateDegree y := by
      simp only [maxCoordinateDegree, Polynomial.natDegree_C_mul hbK]
    by_cases h : ∃ i, (y i).natDegree < maxCoordinateDegree y <;>
      simp only [geometricRootCount, hD, Polynomial.natDegree_C_mul hbK, hprod,
        Polynomial.roots_C_mul _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hbK), h,
        ite_true, ite_false]
  have hsx : (1 + ε) * ((geometricRootCount z : ℝ) - 2) < maxCoordinateDegree x := by
    rw [hroots, hdeg]
    exact hs
  have hzero := (subsum_dvd_and_aeval_eq_zero_of_radical_bound n hn ε hε P hP hhom hbound).2
    x hrel hsx
  let j := IsScalarTower.toAlgHom ℚ (Polynomial ℚ) (RatFunc ℚ)
  have hscaled : (fun i : Fin n ↦ j ((x i.succ).map (Int.castRingHom ℚ))) =
      j (C (b : ℚ)) • (fun i : Fin n ↦ j (f i.succ)) := by
    funext i
    rw [hx, map_mul, Pi.smul_apply, smul_eq_mul]
  have he := congrArg j hzero
  rw [map_zero, MvPolynomial.comp_aeval_apply, hscaled, ABC.Curve.aeval_smul hhom] at he
  apply RatFunc.algebraMap_injective ℚ
  change j (MvPolynomial.aeval _ P) = j 0
  rw [map_zero, MvPolynomial.comp_aeval_apply]
  exact (mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hbQ)))

end AbcDConjecture.Identities
