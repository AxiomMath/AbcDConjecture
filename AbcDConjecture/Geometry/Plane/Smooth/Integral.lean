/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Surface
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Properties
import AbcDConjecture.Geometry.Plane.ChartBaseChange
import AbcDConjecture.Geometry.Plane.SurfaceCharts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Prime.Defs
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sober

/-! # Integrality of the signed projective hypersurface -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Plane

universe u

variable {K : Type u} [Field K]

private noncomputable def diagonalThree (n : ℕ) (b : Fin 3 → Kˣ) : MvPolynomial (Fin 3) K :=
  ∑ j, C (b j : K) * X j ^ n

private theorem eval_diagonalThree_single {n : ℕ} (hn : 0 < n) (b : Fin 3 → Kˣ)
    (i : Fin 3) : eval (fun j ↦ if j = i then 1 else 0) (diagonalThree n b) = (b i : K) := by
  rw [diagonalThree, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hn.ne']
  · simp

private theorem diagonalThree_prime_factor [CharZero K] {n : ℕ} (hn : 0 < n)
    (b : Fin 3 → Kˣ) : ∃ q : MvPolynomial (Fin 3) K, Prime q ∧ q ∣ diagonalThree n b ∧
      ¬ q ^ 2 ∣ diagonalThree n b := by
  let G := diagonalThree n b
  have hG0 : G ≠ 0 := by
    intro h
    have he := eval_diagonalThree_single hn b 0
    change eval _ G = _ at he
    rw [h, map_zero] at he
    exact (b 0).ne_zero he.symm
  have hGu : ¬ IsUnit G := by
    intro h
    have hu := h.map (eval (fun _ : Fin 3 ↦ (0 : K)))
    simp [G, diagonalThree, hn.ne'] at hu
  obtain ⟨q, hq, hqG⟩ := WfDvdMonoid.exists_irreducible_factor hGu hG0
  have hp : Prime q := hq.prime
  refine ⟨q, hp, hqG, ?_⟩
  intro hsq
  have hd : q ∣ pderiv (0 : Fin 3) G := by
    obtain ⟨t, ht⟩ := hsq
    change G = q ^ 2 * t at ht
    rw [ht, pow_two, mul_assoc, pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right q t) _) (dvd_mul_right _ _)
  have hderiv : pderiv (0 : Fin 3) G =
      (C (b 0 : K) * (n : MvPolynomial (Fin 3) K)) * X 0 ^ (n - 1) := by
    change pderiv (0 : Fin 3) (∑ j, C (b j : K) * X j ^ n) = _
    rw [map_sum, Finset.sum_eq_single (0 : Fin 3)]
    · simp [mul_assoc]
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  rw [hderiv] at hd
  have hu : IsUnit (C (b 0 : K) * (n : MvPolynomial (Fin 3) K)) := by
    rw [← map_natCast (C : K →+* MvPolynomial (Fin 3) K), ← map_mul]
    exact (mul_ne_zero (b 0).ne_zero (Nat.cast_ne_zero.mpr hn.ne')).isUnit.map C
  have hx : q ∣ (X 0 : MvPolynomial (Fin 3) K) :=
    hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left fun h ↦
      hp.not_isUnit (isUnit_of_dvd_unit h hu))
  have hXG : (X 0 : MvPolynomial (Fin 3) K) ∣ G :=
    (hq.associated_of_dvd X_prime.irreducible hx).symm.dvd.trans hqG
  have he := eval_diagonalThree_single hn b 1
  change eval _ G = _ at he
  obtain ⟨t, ht⟩ := hXG
  rw [ht, map_mul] at he
  exact (b 1).ne_zero (by simpa using he.symm)

private def scaledTail (a : Fin 4 → Kˣ) (j : Fin 3) : Kˣ := (a 0)⁻¹ * a j.succ

private theorem finSuccEquiv_signedPolynomial (n : ℕ) (a : Fin 4 → Kˣ) :
    finSuccEquiv K 3 (signedPolynomial n a) =
      Polynomial.C (C (a 0 : K)) *
        (Polynomial.X ^ n + Polynomial.C (diagonalThree n (scaledTail a))) := by
  have hC (r : K) : finSuccEquiv K 3 (C r) = Polynomial.C (C r) := by
    rw [finSuccEquiv_apply, eval₂Hom_C]
    rfl
  rw [signedPolynomial, Fin.sum_univ_succ, map_add, map_mul, map_pow, hC,
    finSuccEquiv_X_zero, map_sum, mul_add, diagonalThree, map_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, map_pow, hC, finSuccEquiv_X_succ, scaledTail,
    Units.val_mul, Units.val_inv_eq_inv_val]
  have he : (Polynomial.C (C (a j.succ : K)) : Polynomial (MvPolynomial (Fin 3) K)) =
      Polynomial.C (C (a 0 : K)) * Polynomial.C (C ((a 0 : K)⁻¹ * (a j.succ : K))) := by
    rw [← map_mul Polynomial.C, ← map_mul MvPolynomial.C, mul_inv_cancel_left₀ (a 0).ne_zero]
  simp only [map_mul] at he
  rw [← mul_assoc, ← he]

/-- The signed homogeneous equation is irreducible over every characteristic-zero field. -/
theorem signedPolynomial_irreducible [CharZero K] (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ) :
    Irreducible (signedPolynomial n a) := by
  let G := diagonalThree n (scaledTail a)
  let f := Polynomial.X ^ n + Polynomial.C G
  obtain ⟨q, hq, hqG, hq₂⟩ := diagonalThree_prime_factor hn (scaledTail a)
  let P : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {q}
  have hP : P.IsPrime := Ideal.isPrime_span_singleton_of_prime hq
  have hmonic : f.Monic := Polynomial.leadingCoeff_X_pow_add_C hn
  have hdeg : f.natDegree = n := Polynomial.natDegree_X_pow_add_C
  have hE : f.IsEisensteinAt P := by
    apply hmonic.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro k hk
      rw [hdeg] at hk
      by_cases hz : k = 0
      · subst k
        simpa [f, hn.ne', hn.ne'.symm, P, Ideal.mem_span_singleton] using hqG
      · simp [f, Polynomial.coeff_C, hz, hk.ne]
    · simpa [f, hn.ne', hn.ne'.symm, P, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        using hq₂
  have hirr : Irreducible f := hE.irreducible hP hmonic.isPrimitive (hdeg.symm ▸ hn)
  have hu : IsUnit (Polynomial.C (C (a 0 : K)) : Polynomial (MvPolynomial (Fin 3) K)) :=
    (((a 0).isUnit).map C).map Polynomial.C
  have h : Irreducible (finSuccEquiv K 3 (signedPolynomial n a)) := by
    rw [finSuccEquiv_signedPolynomial]
    exact (irreducible_isUnit_mul hu).mpr hirr
  simpa only [AlgEquiv.symm_apply_apply] using h.map (finSuccEquiv K 3).symm

/-- The homogeneous coordinate ring of the signed hypersurface is a domain. -/
theorem signedSurfaceRing_isDomain [CharZero K] (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ) :
    IsDomain (signedSurfaceRing n a) := by
  let : (signedSurfaceIdeal n a).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (signedPolynomial_irreducible n hn a).prime
  infer_instance

private theorem signedSurfaceQuotient_X_ne_zero (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ) :
    signedSurfaceQuotient n a (X ((0 : Fin 3).succ)) ≠ 0 := by
  intro h
  have hdvd : signedPolynomial n a ∣ (X (0 : Fin 3).succ : MvPolynomial (Fin 4) K) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd := map_dvd (finSuccEquiv K 3) hdvd
  rw [finSuccEquiv_signedPolynomial, finSuccEquiv_X_succ] at hd
  have hc : (Polynomial.C (X (0 : Fin 3)) : Polynomial (MvPolynomial (Fin 3) K)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (X_ne_zero _)
  have hle := Polynomial.natDegree_le_of_dvd hd hc
  rw [Polynomial.natDegree_C_mul ((a 0).isUnit.map C).ne_zero,
    Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at hle
  exact hn.not_ge hle

/-- The signed projective hypersurface is integral over every characteristic-zero field. -/
theorem signedSurface_isIntegral [CharZero K] (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ) :
    IsIntegral (signedSurface n a) := by
  let := signedSurfaceRing_isDomain n hn a
  let A := signedSurfaceGrading n a
  change IsIntegral (Proj A)
  have hb : ¬ HomogeneousIdeal.irrelevant A ≤ ⊥ := by
    intro h
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem A (by decide : 0 < (1 : ℕ))
      ((signedSurfaceQuotient n a).map_mem (isHomogeneous_X K ((0 : Fin 3).succ))))
    exact (signedSurfaceQuotient_X_ne_zero n hn a) (Ideal.mem_bot.mp hm)
  let η : ProjectiveSpectrum A := ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance, hb⟩
  have hg : IsGenericPoint η Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    apply (ProjectiveSpectrum.le_iff_mem_closure A η p).mp
    change η.asHomogeneousIdeal ≤ p.asHomogeneousIdeal
    exact bot_le
  let : IrreducibleSpace (Proj A) := (irreducibleSpace_def _).mpr hg.isIrreducible
  let (x : Proj A) : _root_.IsReduced ((Proj A).presheaf.stalk x) := by
    let P := x.asHomogeneousIdeal.toIdeal
    let : P.IsPrime := x.isPrime
    let := IsLocalization.isDomain_of_local_atPrime (P := P) (inferInstance : P.IsPrime)
    have : _root_.IsReduced (HomogeneousLocalization.AtPrime A P) :=
      isReduced_of_injective (algebraMap _ (Localization.AtPrime P))
        (HomogeneousLocalization.val_injective _)
    let e := (Proj.stalkIso A x).commRingCatIsoToRingEquiv
    exact isReduced_of_injective e e.injective
  let : IsReduced (Proj A) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end AbcDConjecture.Plane
