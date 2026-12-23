/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Remark 6.2: integral descent of a projectively fixed polynomial tuple -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Polynomial

private theorem monic_tuple_fixed {ι : Type*} [Finite ι] (p q : ι → qbar[X]) (j : ι)
    (hp : (p j).Monic) (hq : (q j).Monic) (hd : (q j).natDegree ≤ (p j).natDegree)
    (hroot : ∀ b : qbar, ∃ i, (p i).eval b ≠ 0) (h : ∀ i, q i * p j = p i * q j) :
    ∀ i, q i = p i := by
  classical
  let := Fintype.ofFinite ι
  have hu : IsUnit (Finset.univ.gcd p) := by
    rw [isUnit_iff_degree_eq_zero]
    by_contra hdeg
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root _ hdeg
    obtain ⟨i, hi⟩ := hroot b
    exact hi (hb.dvd (Finset.gcd_dvd (Finset.mem_univ i)))
  have hh : p j ∣ Finset.univ.gcd (fun i ↦ p i * q j) :=
    Finset.dvd_gcd fun i _ ↦ by rw [← h]; exact dvd_mul_left _ _
  have hdvd := hh.trans (Finset.gcd_mul_right' Finset.univ p (q j)).dvd
  have eq : q j = p j := eq_of_monic_of_dvd_of_natDegree_le hp hq
    (hdvd.trans (by simpa using ((associated_one_iff_isUnit.mpr hu).mul_right (q j)).dvd)) hd
  exact fun i ↦ mul_right_cancel₀ hp.ne_zero (by rw [h, eq])

private theorem joint_integer_multiple {ι : Type*} [Finite ι] (q : ι → ℚ[X]) :
    ∃ (x : ι → ℤ[X]) (b : ℤ), b ≠ 0 ∧ ∀ i, (x i).map (Int.castRingHom ℚ) = C (b : ℚ) * q i := by
  classical
  have hfin : (⋃ i, Set.range (q i).coeff).Finite :=
    Set.finite_iUnion fun i ↦ (q i).finite_range_coeff
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ℤ) hfin.toFinset
  have hq (i : ι) : ∃ x : ℤ[X], x.map (Int.castRingHom ℚ) = C ((b : ℤ) : ℚ) * q i := by
    apply (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr ?_)
    intro n
    rw [coeff_C_mul]
    have hn := hb ((q i).coeff n) (hfin.mem_toFinset.mpr (Set.mem_iUnion_of_mem i
      (Set.mem_range_self n)))
    obtain ⟨a, ha⟩ := hn
    exact ⟨a, by simpa [zsmul_eq_mul] using ha⟩
  choose x hx using hq
  exact ⟨x, b, nonZeroDivisors.coe_ne_zero b, hx⟩

/-- In the descent argument of §6 Remark 6.2, scalar conjugation fixing all ratios of a
root-free tuple ensures that one common scalar makes the entire tuple integral. -/
public theorem exists_integral_representative {ι : Type*} [Finite ι] (p : ι → Polynomial qbar)
    (j : ι) (hj : p j ≠ 0) (hroot : ∀ b : qbar, ∃ i, (p i).eval b ≠ 0)
    (hconj : ∀ (σ : qbar ≃ₐ[ℚ] qbar) i,
      (p i).map (σ : qbar →+* qbar) * p j = p i * (p j).map (σ : qbar →+* qbar)) :
    ∃ (x : ι → Polynomial ℤ) (k : qbar), k ≠ 0 ∧
      ∀ i, (x i).map (Int.castRingHom qbar) = C k * p i := by
  classical
  let := Fintype.ofFinite ι
  let a := (p j).leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hj)
  let v i := p i * C a
  have hv : (v j).Monic := monic_mul_leadingCoeff_inv hj
  have hr (b : qbar) : ∃ i, (v i).eval b ≠ 0 := by
    obtain ⟨i, hi⟩ := hroot b
    exact ⟨i, by simpa [v, ha] using hi⟩
  have hfix (σ : qbar ≃ₐ[ℚ] qbar) : ∀ i, (v i).map (σ : qbar →+* qbar) = v i := by
    apply monic_tuple_fixed v _ j hv (hv.map _) natDegree_map_le hr
    intro i
    dsimp only [v]
    simp only [Polynomial.map_mul, map_C]
    calc
      _ = ((p i).map (σ : qbar →+* qbar) * p j) * (C (σ a) * C a) := by ac_rfl
      _ = _ := by rw [hconj]; ac_rfl
  have hlift (i : ι) : ∃ q : ℚ[X], q.map (algebraMap ℚ qbar) = v i := by
    refine (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun n ↦ ?_)
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact (coeff_map _ _).symm.trans (congrArg (fun p : qbar[X] ↦ p.coeff n) (hfix σ i))
  choose q hq using hlift
  obtain ⟨x, b, hb, hx⟩ := joint_integer_multiple q
  refine ⟨x, (b : qbar) * a, mul_ne_zero (Int.cast_ne_zero.mpr hb) ha, fun i ↦ ?_⟩
  have hh := congrArg (Polynomial.map (algebraMap ℚ qbar)) (hx i)
  have hh' : (algebraMap ℚ qbar).comp (Int.castRingHom ℚ) = Int.castRingHom qbar :=
    Subsingleton.elim _ _
  simpa [Polynomial.map_map, hh', hq, v, mul_assoc, mul_comm, mul_left_comm] using hh

end AbcDConjecture.Images
