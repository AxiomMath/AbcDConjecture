/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Model
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.Ring.Basic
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
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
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

/-! # Integrality and degree of the diagonal plane curve -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Remarks.Fermat

universe u

variable {K : Type u} [Field K]

private noncomputable def diagonalTail (n : ℕ) (b : Fin 2 → Kˣ) : MvPolynomial (Fin 2) K :=
  ∑ j, C (b j : K) * X j ^ n

private theorem eval_diagonalTail_single {n : ℕ} (hn : 0 < n) (b : Fin 2 → Kˣ)
    (i : Fin 2) : eval (fun j ↦ if j = i then 1 else 0) (diagonalTail n b) = (b i : K) := by
  rw [diagonalTail, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, hn.ne']
  · simp

private theorem diagonalTail_prime_factor [CharZero K] {n : ℕ} (hn : 0 < n)
    (b : Fin 2 → Kˣ) : ∃ q : MvPolynomial (Fin 2) K, Prime q ∧ q ∣ diagonalTail n b ∧
      ¬ q ^ 2 ∣ diagonalTail n b := by
  let G := diagonalTail n b
  have hG0 : G ≠ 0 := by
    intro h
    have he := eval_diagonalTail_single hn b 0
    change eval _ G = _ at he
    rw [h, map_zero] at he
    exact (b 0).ne_zero he.symm
  have hGu : ¬ IsUnit G := by
    intro h
    have hu := h.map (eval (fun _ : Fin 2 ↦ (0 : K)))
    simp [G, diagonalTail, hn.ne'] at hu
  obtain ⟨q, hq, hqG⟩ := WfDvdMonoid.exists_irreducible_factor hGu hG0
  have hp : Prime q := hq.prime
  refine ⟨q, hp, hqG, ?_⟩
  intro hsq
  have hd : q ∣ pderiv (0 : Fin 2) G := by
    obtain ⟨t, ht⟩ := hsq
    change G = q ^ 2 * t at ht
    rw [ht, pow_two, mul_assoc, pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right q t) _) (dvd_mul_right _ _)
  have hderiv : pderiv (0 : Fin 2) G =
      (C (b 0 : K) * (n : MvPolynomial (Fin 2) K)) * X 0 ^ (n - 1) := by
    change pderiv (0 : Fin 2) (∑ j, C (b j : K) * X j ^ n) = _
    rw [map_sum, Finset.sum_eq_single (0 : Fin 2)]
    · simp [mul_assoc]
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  rw [hderiv] at hd
  have hu : IsUnit (C (b 0 : K) * (n : MvPolynomial (Fin 2) K)) := by
    rw [← map_natCast (C : K →+* MvPolynomial (Fin 2) K), ← map_mul]
    exact (mul_ne_zero (b 0).ne_zero (Nat.cast_ne_zero.mpr hn.ne')).isUnit.map C
  have hx : q ∣ (X 0 : MvPolynomial (Fin 2) K) :=
    hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left fun h ↦
      hp.not_isUnit (isUnit_of_dvd_unit h hu))
  have hXG : (X 0 : MvPolynomial (Fin 2) K) ∣ G :=
    (hq.associated_of_dvd X_prime.irreducible hx).symm.dvd.trans hqG
  have he := eval_diagonalTail_single hn b 1
  change eval _ G = _ at he
  obtain ⟨t, ht⟩ := hXG
  rw [ht, map_mul] at he
  exact (b 1).ne_zero (by simpa using he.symm)

private def scaledTail (a : Fin 3 → Kˣ) (j : Fin 2) : Kˣ := (a 0)⁻¹ * a j.succ

private theorem finSuccEquiv_diagonalPolynomial (n : ℕ) (a : Fin 3 → Kˣ) :
    finSuccEquiv K 2 (diagonalPolynomial n a) =
      Polynomial.C (C (a 0 : K)) *
        (Polynomial.X ^ n + Polynomial.C (diagonalTail n (scaledTail a))) := by
  have hC (r : K) : finSuccEquiv K 2 (C r) = Polynomial.C (C r) := by
    rw [finSuccEquiv_apply, eval₂Hom_C]
    rfl
  rw [diagonalPolynomial, Fin.sum_univ_succ, map_add, map_mul, map_pow, hC,
    finSuccEquiv_X_zero, map_sum, mul_add, diagonalTail, map_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, map_pow, hC, finSuccEquiv_X_succ, scaledTail,
    Units.val_mul, Units.val_inv_eq_inv_val]
  have he : (Polynomial.C (C (a j.succ : K)) : Polynomial (MvPolynomial (Fin 2) K)) =
      Polynomial.C (C (a 0 : K)) * Polynomial.C (C ((a 0 : K)⁻¹ * (a j.succ : K))) := by
    rw [← map_mul Polynomial.C, ← map_mul MvPolynomial.C, mul_inv_cancel_left₀ (a 0).ne_zero]
  simp only [map_mul] at he
  rw [← mul_assoc, ← he]

variable [CharZero K]

/-- The diagonal homogeneous equation is irreducible over every characteristic-zero field. -/
theorem diagonalPolynomial_irreducible (n : ℕ) (hn : 0 < n) (a : Fin 3 → Kˣ) :
    Irreducible (diagonalPolynomial n a) := by
  let G := diagonalTail n (scaledTail a)
  let f := Polynomial.X ^ n + Polynomial.C G
  obtain ⟨q, hq, hqG, hq₂⟩ := diagonalTail_prime_factor hn (scaledTail a)
  let P : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {q}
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
  have hu : IsUnit (Polynomial.C (C (a 0 : K)) : Polynomial (MvPolynomial (Fin 2) K)) :=
    (((a 0).isUnit).map C).map Polynomial.C
  have h : Irreducible (finSuccEquiv K 2 (diagonalPolynomial n a)) := by
    rw [finSuccEquiv_diagonalPolynomial]
    exact (irreducible_isUnit_mul hu).mpr hirr
  simpa only [AlgEquiv.symm_apply_apply] using h.map (finSuccEquiv K 2).symm

/-- The homogeneous coordinate ring of the diagonal hypersurface is a domain. -/
theorem diagonalRing_isDomain (n : ℕ) (hn : 0 < n) (a : Fin 3 → Kˣ) :
    IsDomain (diagonalRing n a) := by
  let : (diagonalIdeal n a).IsPrime :=
    Ideal.isPrime_span_singleton_of_prime (diagonalPolynomial_irreducible n hn a).prime
  infer_instance

omit [CharZero K] in
private theorem diagonalQuotient_X_ne_zero (n : ℕ) (hn : 0 < n) (a : Fin 3 → Kˣ) :
    diagonalQuotient n a (X ((0 : Fin 2).succ)) ≠ 0 := by
  intro h
  have hdvd : diagonalPolynomial n a ∣ (X (0 : Fin 2).succ : MvPolynomial (Fin 3) K) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hd := map_dvd (finSuccEquiv K 2) hdvd
  rw [finSuccEquiv_diagonalPolynomial, finSuccEquiv_X_succ] at hd
  have hc : (Polynomial.C (X (0 : Fin 2)) : Polynomial (MvPolynomial (Fin 2) K)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (X_ne_zero _)
  have hle := Polynomial.natDegree_le_of_dvd hd hc
  rw [Polynomial.natDegree_C_mul ((a 0).isUnit.map C).ne_zero,
    Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_C] at hle
  exact hn.not_ge hle

/-- The diagonal projective hypersurface is integral over every characteristic-zero field. -/
theorem diagonalCurve_isIntegral (n : ℕ) (hn : 0 < n) (a : Fin 3 → Kˣ) :
    IsIntegral (diagonalCurve n a) := by
  let := diagonalRing_isDomain n hn a
  let A := diagonalGrading n a
  change IsIntegral (Proj A)
  have hb : ¬ HomogeneousIdeal.irrelevant A ≤ ⊥ := by
    intro h
    have hm := h (HomogeneousIdeal.mem_irrelevant_of_mem A (by decide : 0 < (1 : ℕ))
      ((diagonalQuotient n a).map_mem (isHomogeneous_X K ((0 : Fin 2).succ))))
    exact (diagonalQuotient_X_ne_zero n hn a) (Ideal.mem_bot.mp hm)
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

/-- The equation has total degree exactly `k` for positive `k`. -/
theorem diagonalPolynomial_totalDegree (k : ℕ) (hk : 0 < k) (a : Fin 3 → Kˣ) :
    (diagonalPolynomial k a).totalDegree = k :=
  (diagonalPolynomial_isHomogeneous k a).totalDegree (diagonalPolynomial_irreducible k hk a).ne_zero

end AbcDConjecture.Remarks.Fermat
