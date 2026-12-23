/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import AbcDConjecture.Transcendence.CurvePeriods.Approx.Form
import AbcDConjecture.Transcendence.Geo.Scheme.Normalize
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.SetTheory.Cardinal.Defs

/-!
# Volume growth and saturation in a field extension

Powers of a finitely generated subspace have polynomially bounded dimensions, with exponent
bounded by the transcendence degree of the ambient field extension. A uniform bound on poles
at all valuation subrings yields membership in powers of a fixed finitely generated subspace.
-/

namespace AbcDConjecture.Vojta.Geometry.Volume

open scoped Pointwise
open Module

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- If `F` has transcendence degree at most `d` over `K`, the dimension of the `n`th power
of a finitely generated `K`-subspace of `F` is at most `C * (n + 1)^d` for a fixed `C`. -/
public lemma growth {V : Submodule K F} (h : V.FG)
    {d : ℕ} (hd : Algebra.trdeg K F ≤ d) :
    ∃ C : ℕ, ∀ n : ℕ, finrank K ↥(V ^ n) ≤ C * (n + 1) ^ d := by
  obtain ⟨s, rfl⟩ := h
  let A := Algebra.adjoin K (s : Set F)
  have : Algebra.FiniteType K A := A.fg_iff_finiteType.mp ⟨s, rfl⟩
  have hdim : ringKrullDim A ≤ d := by
    obtain ⟨e, f, hf, hint⟩ := exists_integral_inj_algHom_of_fg K A
    let R := MvPolynomial (Fin e) K
    let : Algebra R A := f.toRingHom.toAlgebra
    have : Algebra.IsIntegral R A := algebraMap_isIntegral_iff.mp hint
    have he : e ≤ d := by
      have ht := (trdeg_le_of_injective f hf).trans
        ((trdeg_le_of_injective A.val Subtype.val_injective).trans hd)
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_mk_fin] at ht
      exact_mod_cast ht
    -- Incomparability makes contraction strictly monotone along chains of primes.
    have hc : StrictMono (PrimeSpectrum.comap (algebraMap R A)) := by
      intro p q hpq
      apply (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
      exact Ideal.IsIntegral.under_lt_under (R := R)
        ((PrimeSpectrum.asIdeal_lt_asIdeal p q).mpr hpq)
    calc
      ringKrullDim A ≤ ringKrullDim R := Order.krullDim_le_of_strictMono _ hc
      _ = e := by simp [R]
      _ ≤ d := by exact_mod_cast he
  let x (i : s) : A := ⟨i, Algebra.subset_adjoin i.property⟩
  obtain ⟨C, hC⟩ := Transcendence.CurvePeriods.Approx.Form.growth (k := K) x hdim
  refine ⟨C, fun n ↦ ?_⟩
  obtain ⟨U, hU, hr, hm⟩ := hC n
  refine (Submodule.finrank_mono ?_).trans
    ((Submodule.finrank_map_le A.val.toLinearMap U).trans hr)
  rw [Submodule.span_pow, Submodule.span_le]
  intro y hy
  obtain ⟨w, hw, rfl⟩ := Set.mem_pow_iff_prod.mp hy
  refine ⟨_, hm n le_rfl (fun i ↦ ⟨w i, hw i⟩), ?_⟩
  rw [AlgHom.toLinearMap_apply, map_prod]
  rfl

open Polynomial

private lemma finite_normalization [CharZero K] [Algebra.EssFiniteType K F]
    (R : Subalgebra K F[X]) (h : R.FG) :
    Module.Finite R (integralClosure R F[X]) := by
  let E := FractionRing F[X]
  have : Algebra.EssFiniteType K F[X] := .comp _ F _
  have : Algebra.EssFiniteType F[X] E := .of_isLocalization _ (nonZeroDivisors F[X])
  let S := integralClosure R F[X]
  refine (RingHom.finite_algebraMap (A := R) (B := S)).mp ?_
  let g := (algebraMap F[X] E).comp S.val.toRingHom
  exact AbcDConjecture.RingHom.IsIntegral.finite_of_into_field (g := g) (u := algebraMap K R)
    (fun _ ↦ Algebra.IsIntegral.isIntegral (R := R) _)
    (RingHom.finiteType_algebraMap.mpr (R.fg_iff_finiteType.mp h))
    ((IsFractionRing.injective F[X] E).comp Subtype.val_injective)
    ((RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType K F[X]›).comp
      (RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType F[X] E›))

private lemma isIntegral_of_mem_valuationSubrings (R : Type*) [CommRing R]
    {E : Type*} [Field E] [Algebra R E] (x : E)
    (h : ∀ V : ValuationSubring E, (∀ r, algebraMap R E r ∈ V) → x ∈ V) :
    IsIntegral R x := by
  let S := integralClosure R E
  have : IsIntegrallyClosedIn S.toSubring E := inferInstanceAs (IsIntegrallyClosedIn S E)
  change x ∈ S.toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := S.toSubring), Subring.mem_iInf]
  rintro ⟨V, hV⟩
  exact h V fun r ↦ hV (S.algebraMap_mem r)

private lemma cone_mem (s : Set F) (n : ℕ) (x : F)
    (h : ∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
      ∃ y ∈ s, ∃ z ∈ V, x = y ^ n * z) :
    C x * X ^ n ∈ integralClosure (Algebra.adjoin K ((fun y ↦ C y * X) '' s)) F[X] := by
  let R := Algebra.adjoin K ((fun y ↦ C y * X) '' s)
  let E := FractionRing F[X]
  let i := algebraMap F[X] E
  change IsIntegral R _
  rw [← isIntegral_algebraMap_iff (B := E)]
  apply isIntegral_of_mem_valuationSubrings
  intro V hV
  have mem (p : F[X]) (hp : p ∈ R) : i p ∈ V := hV ⟨p, hp⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := h (V.comap (i.comp C)) fun a ↦ mem _ (R.algebraMap_mem a)
  rw [map_mul C, map_pow, mul_right_comm _ (C z), ← mul_pow, map_mul, map_pow]
  exact mul_mem (pow_mem (mem _ (Algebra.subset_adjoin ⟨_, hy, rfl⟩)) _) hz

private lemma coeff_mem {s : Set F} {W : Submodule K F} (hs : s ⊆ W)
    (p : F[X]) (hp : p ∈ Algebra.adjoin K ((fun y ↦ C y * X) '' s)) :
    ∀ n : ℕ, p.coeff n ∈ W ^ n := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨y, hy, rfl⟩ := hp
    intro n
    rw [coeff_C_mul, coeff_X]
    split
    · subst n; simpa using hs hy
    · rw [mul_zero]
      exact zero_mem _
  | algebraMap a =>
    intro n
    rw [show algebraMap K F[X] a = C (algebraMap K F a) from rfl, coeff_C]
    split
    · subst n
      rw [pow_zero]
      exact ⟨a, by simp [Algebra.smul_def]⟩
    · exact zero_mem _
  | add _ _ _ _ h g => intro n; rw [coeff_add]; exact add_mem (h n) (g n)
  | mul _ _ _ _ h g =>
    intro n
    rw [coeff_mul]
    refine sum_mem fun i hi ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hi, pow_add]
    exact Submodule.mul_mem_mul (h _) (g _)

/-- If at every valuation over `K` the poles of `x` are bounded by those of the `n`th
power of some member of a fixed finite set, then `x` lies in `W ^ (n + 1)` for a fixed
finitely generated `K`-subspace `W`. -/
public theorem saturation [CharZero K] [Algebra.EssFiniteType K F] {s : Set F}
    (hs : s.Finite) :
    ∃ W : Submodule K F, W.FG ∧ ∀ (n : ℕ) (x : F),
      (∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
        ∃ y ∈ s, ∃ z ∈ V, x = y ^ n * z) →
      x ∈ W ^ (n + 1) := by
  let R := Algebra.adjoin K ((fun y ↦ C y * X) '' s)
  let S := integralClosure R F[X]
  have : Module.Finite R S := finite_normalization R
    (Subalgebra.fg_def.mpr ⟨_, hs.image _, rfl⟩)
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let W := Submodule.span K (insert 1 (s ∪ ⋃ i, Set.range (p i).val.coeff))
  have one : 1 ≤ W := Submodule.one_le.mpr (Submodule.subset_span (Or.inl rfl))
  refine ⟨W, Submodule.fg_span ((hs.union (Set.finite_iUnion fun i ↦
    finite_range_coeff _)).insert 1), ?_⟩
  intro n x h
  let q : S := ⟨_, cone_mem s n x h⟩
  obtain ⟨a, he⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show q ∈ Submodule.span R (Set.range p) by rw [hp]; trivial)
  have eq : C x * X ^ n = ∑ i, (a i).val * (p i).val :=
    (congrArg S.val he.symm).trans (map_sum ..)
  have sub : s ⊆ W := fun _ hy ↦ Submodule.subset_span (Or.inr (Or.inl hy))
  rw [show x = (C x * X ^ n).coeff n by simp, eq, finsetSum_coeff]
  refine sum_mem fun i _ ↦ ?_
  rw [coeff_mul, pow_succ]
  refine sum_mem fun j hj ↦ Submodule.mul_mem_mul ?_ ?_
  · have le : j.1 ≤ n := Nat.le.intro (Finset.mem_antidiagonal.mp hj)
    exact (pow_le_pow_right₀ one le) (coeff_mem sub _ (a i).property _)
  · exact Submodule.subset_span (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, _, rfl⟩)))

end AbcDConjecture.Vojta.Geometry.Volume
