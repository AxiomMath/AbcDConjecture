/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Set.Insert
import Mathlib.Order.KrullDimension
import Mathlib.Order.RelSeries
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Tactic.FinCases

/-! # Curves lying over a fixed plane equation in a finite mixed-power cover -/

namespace AbcDConjecture.Corvaja

open Vojta.Unbounded.Four MvPolynomial

private lemma finite_plane_primes {k : Type} [Field k]
    (P : MvPolynomial (Fin 2) k) (hP : P ≠ 0) :
    {J : PrimeSpectrum (MvPolynomial (Fin 2) k) | P ∈ J.asIdeal ∧ ¬J.asIdeal.IsMaximal}.Finite := by
  classical
  let R := MvPolynomial (Fin 2) k
  obtain ⟨f, hf, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P hP
  apply Set.Finite.of_finite_image (f := PrimeSpectrum.asIdeal)
  · apply ((f.toFinset.finite_toSet).image (fun p ↦ Ideal.span ({p} : Set R))).subset
    rintro _ ⟨J, ⟨hPJ, hJ⟩, rfl⟩
    obtain ⟨p, hp, hpJ⟩ := (J.isPrime.multiset_prod_mem_iff_exists_mem f).mp
      (J.asIdeal.mem_of_dvd hassoc.dvd' hPJ)
    have hp' := hf p hp
    have hle : Ideal.span {p} ≤ J.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpJ)
    refine ⟨p, by simpa using hp, ?_⟩
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J.asIdeal J.isPrime.ne_top
    let O : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
    let Q : PrimeSpectrum R := ⟨Ideal.span {p}, Ideal.isPrime_span_singleton_of_prime hp'⟩
    let T : PrimeSpectrum R := ⟨M, hM.isPrime⟩
    have hOQ : O < Q := (PrimeSpectrum.asIdeal_lt_asIdeal O Q).mp
      (bot_lt_iff_ne_bot.mpr (fun h ↦ hp'.ne_zero (Ideal.span_singleton_eq_bot.mp h)))
    have hQJ : Q < J := (PrimeSpectrum.asIdeal_lt_asIdeal Q J).mp (lt_of_le_of_ne hle hne)
    have hJT : J < T := (PrimeSpectrum.asIdeal_lt_asIdeal J T).mp
      (lt_of_le_of_ne hJM (fun h ↦ hJ (h ▸ hM)))
    let s : LTSeries (PrimeSpectrum R) := RelSeries.singleton _ O
    let s₁ := s.snoc Q (by simpa [s] using hOQ)
    let s₂ := s₁.snoc J (by simpa [s₁] using hQJ)
    let s₃ := s₂.snoc T (by simpa [s₂] using hJT)
    have hd : ringKrullDim R = 2 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    have hn := Order.LTSeries.length_le_krullDim s₃
    change (3 : WithBot ℕ∞) ≤ ringKrullDim R at hn
    rw [hd] at hn
    exact (by decide : ¬((3 : WithBot ℕ∞) ≤ 2)) hn
  · intro J _ Q _ h
    exact PrimeSpectrum.ext h

private lemma constants_of_maximal {k F : Type} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] (v : Fin 2 → F)
    (h : (vanishingIdeal k {v}).IsMaximal) : ∃ b : Fin 2 → k, ∀ i, algebraMap k F (b i) = v i := by
  obtain ⟨b, hb⟩ := eq_vanishingIdeal_singleton_of_isMaximal k h
  refine ⟨b, fun i ↦ ?_⟩
  have hm : X i - C (b i) ∈ vanishingIdeal k {v} := by
    rw [hb, mem_vanishingIdeal_singleton_iff]
    simp
  exact (sub_eq_zero.mp (by simpa using (mem_vanishingIdeal_singleton_iff v _).mp hm)).symm

/-- A nonzero plane constraint meets the monic mixed-power cover in only finitely many
  possible curve components. -/
public theorem finite_above
    {k : Type} [Field k] [IsAlgClosed k] {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (P : MvPolynomial (Fin 2) k) (hP : P ≠ 0) :
    {I : Ideal (MvPolynomial (Fin 3) k) | ∃ (F : Type) (_ : Field F) (_ : Algebra k F)
      (x y z : F), (Nonconstant k x ∨ Nonconstant k y ∨ Nonconstant k z) ∧
      x ^ a + y ^ a + z ^ c = 1 ∧ aeval ![x, y] P = 0 ∧
      I = vanishingIdeal k {![x, y, z]}}.Finite := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let R := MvPolynomial (Fin 2) k
  let q : R := 1 - X 0 ^ n.succ - X 1 ^ n.succ
  let f : Polynomial R := Polynomial.X ^ c - Polynomial.C q
  let S := AdjoinRoot f
  let : Module.Finite R S := (Polynomial.monic_X_pow_sub_C q hc.ne').finite_adjoinRoot
  let toCover : MvPolynomial (Fin 3) k →ₐ[k] S :=
    aeval ![AdjoinRoot.of f (X 0), AdjoinRoot.of f (X 1), AdjoinRoot.root f]
  have hfin := Algebra.QuasiFinite.finite_comap_preimage (S := S) (finite_plane_primes P hP)
  apply (hfin.image (fun J ↦ J.asIdeal.comap toCover.toRingHom)).subset
  rintro I ⟨F, _, _, x, y, z, hn, heq, hzero, rfl⟩
  let evalPlane : R →ₐ[k] F := aeval ![x, y]
  have hX₀ : evalPlane (X 0) = x := aeval_X _ _
  have hX₁ : evalPlane (X 1) = y := aeval_X _ _
  have hz : z ^ c = 1 - x ^ n.succ - y ^ n.succ := by
    rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    simpa only [add_comm, add_left_comm, add_assoc] using heq
  have hf : f.eval₂ evalPlane.toRingHom z = 0 := by
    simp [f, q, Polynomial.eval₂_sub, Polynomial.eval₂_pow, hX₀, hX₁, hz]
  let lift : S →ₐ[k] F := AdjoinRoot.liftAlgHom f evalPlane z hf
  have hof (p : R) : lift (AdjoinRoot.of f p) = evalPlane p :=
    AdjoinRoot.liftAlgHom_of f evalPlane z hf p
  have hroot : lift (AdjoinRoot.root f) = z := AdjoinRoot.liftAlgHom_root f evalPlane z hf
  have hcomp : lift.comp toCover = aeval ![x, y, z] := by
    ext i
    fin_cases i <;> simp [toCover, hof, hroot, hX₀, hX₁]
  let J : PrimeSpectrum S := ⟨RingHom.ker lift.toRingHom, RingHom.ker_isPrime _⟩
  refine ⟨J, ?_, ?_⟩
  · have hplane : (PrimeSpectrum.comap (algebraMap R S) J).asIdeal =
        vanishingIdeal k {(![x, y] : Fin 2 → F)} := by
      ext p
      change lift (algebraMap R S p) = 0 ↔ _
      rw [AdjoinRoot.algebraMap_eq, hof, mem_vanishingIdeal_singleton_iff]
    change P ∈ (PrimeSpectrum.comap (algebraMap R S) J).asIdeal ∧
      ¬(PrimeSpectrum.comap (algebraMap R S) J).asIdeal.IsMaximal
    rw [hplane]
    refine ⟨(mem_vanishingIdeal_singleton_iff _ _).mpr hzero, fun hm ↦ ?_⟩
    obtain ⟨b, hb⟩ := constants_of_maximal _ hm
    have hx : algebraMap k F (b 0) = x := hb 0
    have hy : algebraMap k F (b 1) = y := hb 1
    rcases hn with hn | hn | hn
    · exact hn ⟨_, hx⟩
    · exact hn ⟨_, hy⟩
    · have hI : IsIntegral k z := by
        refine ⟨Polynomial.X ^ c - Polynomial.C (1 - b 0 ^ n.succ - b 1 ^ n.succ),
          Polynomial.monic_X_pow_sub_C _ hc.ne', ?_⟩
        simp [hx, hy, hz]
      exact hn.transcendental hI.isAlgebraic
  · ext p
    change (lift.comp toCover) p = 0 ↔ _
    rw [hcomp, mem_vanishingIdeal_singleton_iff]

end AbcDConjecture.Corvaja
