/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Fermat.Curves.ProjectionField
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The degree and geometric Jacobian of the plane image -/

public section

namespace AbcDConjecture.Plane

open scoped Polynomial

variable {K : Type*} [Field K]

/-- The actual homogeneous equation in projective coordinates `[Y : X : Z]`
of the diagonal plane image. -/
@[expose] noncomputable def diagonalPlaneEquation (n : ℕ) (A B : K) :
    MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 ^ n -
    (MvPolynomial.C B * MvPolynomial.X 1 ^ n + MvPolynomial.C A * MvPolynomial.X 2 ^ n)

/-- All terms in the projective equation have degree `n`. -/
theorem diagonalPlaneEquation_homogeneous (n : ℕ) (A B : K) :
    (diagonalPlaneEquation n A B).IsHomogeneous n :=
  (MvPolynomial.isHomogeneous_X_pow _ _).sub
    ((MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).add
      (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _))

/-- The degree of the projective plane equation is `n`. -/
theorem diagonalPlaneEquation_degree {n : ℕ} (hn : 0 < n) (A B : K) :
    (diagonalPlaneEquation n A B).totalDegree = n := by
  apply (diagonalPlaneEquation_homogeneous n A B).totalDegree
  intro h
  have hz := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → K)) h
  simp [diagonalPlaneEquation, hn.ne'] at hz

/-- The diagonal plane curve is geometrically nonsingular: over every field extension
its homogeneous partial derivatives have no common projective zero. -/
theorem diagonalPlaneEquation_jacobian [CharZero K] {E : Type*} [Field E] [Algebra K E]
    {n : ℕ} (hn : 0 < n) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    (x : Fin 3 → E) (hx : x ≠ 0) :
    ∃ i, MvPolynomial.aeval x (MvPolynomial.pderiv i (diagonalPlaneEquation n A B)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let : CharZero E := Algebra.charZero_of_charZero K E
  have hnE : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hAE : algebraMap K E A ≠ 0 := (map_ne_zero (algebraMap K E)).mpr hA
  have hBE : algebraMap K E B ≠ 0 := (map_ne_zero (algebraMap K E)).mpr hB
  refine ⟨i, ?_⟩
  fin_cases i
  · have hi₀ : x 0 ≠ 0 := hi
    simp [diagonalPlaneEquation, MvPolynomial.pderiv_X, Derivation.leibniz, hnE, hi₀]
  · have hi₁ : x 1 ≠ 0 := hi
    simp [diagonalPlaneEquation, MvPolynomial.pderiv_X, Derivation.leibniz, hnE, hBE, hi₁]
  · have hi₂ : x 2 ≠ 0 := hi
    simp [diagonalPlaneEquation, MvPolynomial.pderiv_X, Derivation.leibniz, hnE, hAE, hi₂]

open MvPolynomial in
private theorem diagonalBinary_eisenstein [CharZero K] [IsAlgClosed K] {n : ℕ}
    (hn : 0 < n) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    let G : MvPolynomial (Fin 2) K := C B * X 0 ^ n + C A * X 1 ^ n
    ∃ q, Prime q ∧ q ∣ G ∧ ¬ q ^ 2 ∣ G := by
  let p : K[X] := Polynomial.C B * Polynomial.X ^ n + Polynomial.C A
  have hp : p.natDegree = n := by
    rw [show p = Polynomial.C B * (Polynomial.X ^ n + Polynomial.C (A / B)) by
      rw [mul_add, ← map_mul, mul_div_cancel₀ _ hB],
      Polynomial.natDegree_C_mul hB, Polynomial.natDegree_X_pow_add_C]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p
    (Polynomial.natDegree_pos_iff_degree_pos.mp (hp.symm ▸ hn)).ne'
  have hr' : B * r ^ n + A = 0 := by simpa [p, Polynomial.IsRoot] using hr
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact hA (by simpa [hn.ne'] using hr')
  let G : MvPolynomial (Fin 2) K := C B * X 0 ^ n + C A * X 1 ^ n
  let q : MvPolynomial (Fin 2) K := X 0 - C r * X 1
  let e := finSuccEquiv K 1
  have hC (c : K) : e (C c) = Polynomial.C (C c) := by
    rw [show e (C c) = finSuccEquiv K 1 (C c) from rfl, finSuccEquiv_apply, eval₂Hom_C]
    rfl
  have hX : e (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have hZ : e (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have hq : e q = Polynomial.X - Polynomial.C (C r * X 0) := by
    change e (X 0 - C r * X 1) = _
    rw [map_sub, map_mul, hX, hZ, hC, ← map_mul]
  have hqprime : Prime q := by
    have hirr : Irreducible (e q) := hq.symm ▸ (Polynomial.prime_X_sub_C _).irreducible
    have hqi : Irreducible q := by
      simpa only [AlgEquiv.symm_apply_apply] using hirr.map e.symm
    exact hqi.prime
  have heval : (e G).eval (C r * X 0) = 0 := by
    change (e (C B * X 0 ^ n + C A * X 1 ^ n)).eval (C r * X 0) = 0
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hC, hC, hX, hZ,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_C, mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← add_mul, ← map_add, hr',
      map_zero, zero_mul]
  have hdiv : q ∣ G := by
    have hd := Polynomial.X_sub_C_dvd_sub_C_eval (p := e G) (a := C r * X 0)
    rw [heval, map_zero, sub_zero, ← hq] at hd
    simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm hd
  refine ⟨q, hqprime, hdiv, ?_⟩
  intro hs
  have hd : q ∣ pderiv (0 : Fin 2) G := by
    obtain ⟨z, hz⟩ := hs
    change G = q ^ 2 * z at hz
    rw [hz, pow_two, mul_assoc, pderiv_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right q z) _) (dvd_mul_right _ _)
  have hd' : pderiv (0 : Fin 2) G =
      C (B * (n : K)) * X 0 ^ (n - 1) := by
    simp [G, Derivation.leibniz, mul_assoc]
  rw [hd'] at hd
  have hu : IsUnit (C (B * (n : K)) : MvPolynomial (Fin 2) K) :=
    (mul_ne_zero hB (Nat.cast_ne_zero.mpr hn.ne')).isUnit.map C
  have hXdiv := hqprime.dvd_of_dvd_pow ((hqprime.dvd_mul.mp hd).resolve_left
    fun h ↦ hqprime.not_isUnit (isUnit_of_dvd_unit h hu))
  obtain ⟨z, hz⟩ := hXdiv
  have hv := congrArg (eval (![r, 1] : Fin 2 → K)) hz
  exact hr₀ (by simpa only [q, map_sub, map_mul, eval_X, eval_C, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, sub_self, zero_mul] using hv)

/-- The whole projective plane equation is irreducible, so the chart `Z = 1` is dense. -/
theorem diagonalPlaneEquation_irreducible [CharZero K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)
    {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) : Irreducible (diagonalPlaneEquation n A B) := by
  let G : MvPolynomial (Fin 2) K :=
    MvPolynomial.C B * MvPolynomial.X 0 ^ n + MvPolynomial.C A * MvPolynomial.X 1 ^ n
  obtain ⟨q, hq, hqG, hq₂⟩ := diagonalBinary_eisenstein hn hA hB
  let e := MvPolynomial.finSuccEquiv K 2
  let f := Polynomial.X ^ n - Polynomial.C G
  have hC (c : K) : e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    rw [show e (MvPolynomial.C c) = MvPolynomial.finSuccEquiv K 2 (MvPolynomial.C c) from rfl,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C]
    rfl
  have he : e (diagonalPlaneEquation n A B) = f := by
    have hX : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have hY : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 0)
    have hZ : e (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 1)
    simp only [diagonalPlaneEquation, map_sub, map_add, map_mul, map_pow, hC, hX, hY, hZ]
    rw [← Polynomial.C.map_pow, ← Polynomial.C.map_pow, ← Polynomial.C.map_mul,
      ← Polynomial.C.map_mul, ← Polynomial.C.map_add]
  let I := Ideal.span {q}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hq
  have hm : f.Monic := Polynomial.monic_X_pow_sub_C _ hn.ne'
  have hdeg : f.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hc₀ : f.coeff 0 = -G := by
    change (Polynomial.X ^ n - Polynomial.C G).coeff 0 = -G
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow,
      ite_eq_right hn.ne'.symm, zero_sub]
  have hE : f.IsEisensteinAt I := by
    apply hm.isEisensteinAt_of_mem_of_notMem hI.ne_top
    · intro j hj
      rw [hdeg] at hj
      by_cases hj₀ : j = 0
      · subst j
        change f.coeff 0 ∈ Ideal.span {q}
        rwa [hc₀, Ideal.mem_span_singleton, dvd_neg]
      · change (Polynomial.X ^ n - Polynomial.C G).coeff j ∈ I
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hj₀, Polynomial.coeff_X_pow,
          ite_eq_right hj.ne, sub_zero]
        exact I.zero_mem
    · change f.coeff 0 ∉ (Ideal.span {q}) ^ 2
      rwa [hc₀, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
  have h : Irreducible (e (diagonalPlaneEquation n A B)) :=
    he.symm ▸ hE.irreducible hI hm.isPrimitive (hdeg.symm ▸ hn)
  simpa only [AlgEquiv.symm_apply_apply] using h.map e.symm

/-- The normalized projected tuple is the generic affine point of this homogeneous equation. -/
theorem diagonalPlaneEquation_aeval {F : Type*} [Field F] [Algebra K F]
    {n : ℕ} {A B : K} {t y : F}
    (h : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A) :
    MvPolynomial.aeval ![y, t, 1] (diagonalPlaneEquation n A B) = 0 := by
  simpa [diagonalPlaneEquation] using sub_eq_zero.mpr h

end AbcDConjecture.Plane
