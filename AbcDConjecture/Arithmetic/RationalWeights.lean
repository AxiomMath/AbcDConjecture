/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.SetTheory.Cardinal.Finite

/-! # Projective height and radical of primitive integer tuples -/

public section

open NumberField IsDedekindDomain

namespace AbcDConjecture.Vojta.Unbounded

variable {ι : Type*} [Fintype ι]

private theorem rat_absNorm_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.absNorm = (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  change _ = Rat.HeightOneSpectrum.natGenerator v
  rw [Ideal.absNorm_apply]
  change Nat.card ((𝓞 ℚ) ⧸ v.asIdeal) = _
  let e := Ideal.quotientEquiv v.asIdeal _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (Rat.HeightOneSpectrum.span_natGenerator v)
  exact (Nat.card_congr e.toEquiv).trans (Int.card_ideal_quot _)

private theorem rat_valuation_intCast_lt_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) < 1 ↔ (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∣ n.natAbs := by
  change v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ)) < 1 ↔
    Rat.HeightOneSpectrum.natGenerator v ∣ n.natAbs
  rw [v.valuation_lt_one_iff_mem, ← Ideal.apply_mem_of_equiv_iff
    (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), ← Rat.HeightOneSpectrum.span_natGenerator,
    map_intCast, Ideal.mem_span_singleton]
  simpa using
    (Int.natAbs_dvd_natAbs (a := (Rat.HeightOneSpectrum.natGenerator v : ℤ)) (b := n)).symm

/-- Over `ℚ`, the radical of a primitive integral tuple with nonzero entries is the log of
the product of the distinct primes dividing its coordinates. -/
theorem radical_intCast_eq_log_radical (x : ι → ℤ) (hx : ∀ i, x i ≠ 0)
    (hgcd : Finset.univ.gcd x = 1) :
    radical (fun i ↦ (x i : ℚ)) =
      Real.log (UniqueFactorizationMonoid.radical (∏ i, (x i).natAbs) : ℕ) := by
  classical
  let N := ∏ i, (x i).natAbs
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.natAbs_ne_zero.mpr (hx i)
  let primes : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  have hconst (v : HeightOneSpectrum (𝓞 ℚ)) :
      (∀ i j, v.valuation ℚ (x i : ℚ) = v.valuation ℚ (x j : ℚ)) ↔
        (primes v : ℕ) ∉ N.primeFactors := by
    have hle (i : ι) : v.valuation ℚ (x i : ℚ) ≤ 1 :=
      v.valuation_le_one (x i : 𝓞 ℚ)
    have hlt (i : ι) : v.valuation ℚ (x i : ℚ) < 1 ↔ (primes v : ℕ) ∣ (x i).natAbs :=
      rat_valuation_intCast_lt_one_iff v (x i)
    -- Primitivity gives a coordinate not divisible by the prime below `v`.
    have hex : ∃ j, v.valuation ℚ (x j : ℚ) = 1 := by
      by_contra! h
      have hdvd : ((primes v : ℕ) : ℤ) ∣ Finset.univ.gcd x := by
        apply Finset.dvd_gcd_iff.mpr
        intro j _
        apply Int.natAbs_dvd_natAbs.mp
        simpa only [Int.natAbs_natCast] using (hlt j).mp (lt_of_le_of_ne (hle j) (h j))
      rw [hgcd] at hdvd
      have hone : (primes v : ℕ) ∣ 1 := by exact_mod_cast hdvd
      exact (primes v).property.ne_one (Nat.dvd_one.mp hone)
    have hmem : (primes v : ℕ) ∈ N.primeFactors ↔ ∃ i, v.valuation ℚ (x i : ℚ) < 1 := by
      rw [Nat.mem_primeFactors, and_iff_right (primes v).property, and_iff_left hN]
      simp only [N, (Nat.prime_iff.mp (primes v).property).dvd_finsetProd_iff,
        Finset.mem_univ, true_and, ← hlt]
    rw [hmem]
    obtain ⟨j, hj⟩ := hex
    constructor
    · rintro h ⟨i, hi⟩
      exact hi.ne ((h i j).trans hj)
    · intro h i k
      have heq (l : ι) : v.valuation ℚ (x l : ℚ) = 1 :=
        le_antisymm (hle l) (le_of_not_gt fun hl ↦ h ⟨l, hl⟩)
      rw [heq i, heq k]
  let e : {p // p ∈ N.primeFactors} ↪ HeightOneSpectrum (𝓞 ℚ) :=
    (⟨fun p ↦ (⟨p, Nat.prime_of_mem_primeFactors p.property⟩ : Nat.Primes),
      fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h)⟩ :
        {p // p ∈ N.primeFactors} ↪ Nat.Primes).trans primes.symm.toEmbedding
  have he (p : {p // p ∈ N.primeFactors}) : (primes (e p) : ℕ) = p := by
    simp [e]
    rfl
  let S := N.primeFactors.attach.map e
  have hs (v : HeightOneSpectrum (𝓞 ℚ)) : v ∈ S ↔ (primes v : ℕ) ∈ N.primeFactors := by
    change v ∈ N.primeFactors.attach.map e ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨p, _, rfl⟩
      rw [he]
      exact p.property
    · intro hp
      refine ⟨⟨_, hp⟩, Finset.mem_attach _ _, primes.injective ?_⟩
      exact Subtype.ext (he ⟨_, hp⟩)
  simp only [radical, hconst, Module.finrank_self, Nat.cast_one, div_one]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := S)]
  · calc
      _ = ∑ v ∈ S, Real.log (primes v : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [ite_eq_right (not_not_intro ((hs v).mp hv)), rat_absNorm_eq_prime]
      _ = ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
        simp only [S, Finset.sum_map, he]
        exact Finset.sum_attach _ (fun p : ℕ ↦ Real.log (p : ℝ))
      _ = _ := by
        rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
        exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  · intro v hv
    by_contra h
    have hp : (primes v : ℕ) ∉ N.primeFactors := fun hp ↦ h ((hs v).mpr hp)
    exact hv (ite_eq_left hp)

/-- The rational projective height of a primitive integral tuple is the log of its largest
absolute coordinate. -/
theorem tupleHeight_intCast_eq_log_sup_natAbs [Nonempty ι] (x : ι → ℤ)
    (hgcd : Finset.univ.gcd x = 1) :
    tupleHeight (fun i ↦ (x i : ℚ)) = Real.log (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
  have habs : (⨆ i, |x i|) = (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Finset.le_sup (f := fun i ↦ (x i).natAbs) (Finset.mem_univ i))
    · obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i ↦ (x i).natAbs)
      rw [hi, Int.natCast_natAbs]
      exact le_ciSup (f := fun k ↦ |x k|) (Finite.bddAbove_range _) i
  simpa [tupleHeight, Function.comp_def, habs] using Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd

end AbcDConjecture.Vojta.Unbounded
