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
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
import AbcDConjecture.Geometry.Plane.Effective
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Insert
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Linarith.Frontend

/-! # Consequences of refined zero counts for powers of curve functions -/

public section

open scoped BigOperators
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

/-- The rank-two refined estimate forces low-genus ternary solutions to have constant
projective ratios. -/
theorem ternary_constant_of_refined_estimate {K F : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [IsCurve K F]
    (hbound : ∀ (u : Fin 3 → F), (∀ j, u j ≠ 0) → (∑ j, u j) = 0 →
      Module.finrank K (Submodule.span K (Set.range u)) = 2 →
      deg (lineDiv K u) ≤ 2 * ((genus K F : ℤ) - 1) +
        ∑ j, ({P : Place K F | ∃ i, P.ord (u i) < P.ord (u j)}.ncard : ℤ))
    (hg : genus K F ≤ 1) {n : ℕ} (hn : 3 < n) (a : Fin 3 → Kˣ) (x : Fin 3 → F)
    (hs : ∑ i, algebraMap K F (a i : K) * x i ^ n = 0) :
    ∀ i j, x j ≠ 0 → ¬ Nonconstant K (x i / x j) := by
  intro i j hxj hnc
  let u : Fin 3 → F := fun k ↦ algebraMap K F (a k : K) * x k ^ n
  have hn₀ : 0 < n := by omega
  have ha (k : Fin 3) : algebraMap K F (a k : K) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr (a k).ne_zero
  have huj : u j ≠ 0 := mul_ne_zero (ha j) (pow_ne_zero n hxj)
  -- Proportional signed powers would make the original ratio algebraic over K.
  have hnotScalar (c : K) : c • u j ≠ u i := by
    intro hc
    have hpow : algebraMap K F (c * (a j : K) / (a i : K)) = (x i / x j) ^ n := by
      rw [div_pow, map_div₀, div_eq_div_iff (ha i) (pow_ne_zero n hxj), map_mul,
        mul_comm (x i ^ n), mul_assoc]
      simpa only [Algebra.smul_def] using hc
    have hAlg : IsAlgebraic K (x i / x j) :=
      IsAlgebraic.of_pow hn₀ (hpow ▸ isAlgebraic_algebraMap _)
    exact hnc (minpoly.mem_range_of_degree_eq_one K (x i / x j)
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hAlg.isIntegral)))
  have hij : i ≠ j := by
    rintro rfl
    exact hnotScalar 1 (one_smul K _)
  have hui : u i ≠ 0 := by
    intro h
    exact hnotScalar 0 ((zero_smul K _).trans h.symm)
  have hthird (k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j) : u k = -(u i + u j) := by
    have hi : i ∉ ({j, k} : Finset (Fin 3)) := by simp [hij, hki.symm]
    have hj : j ∉ ({k} : Finset (Fin 3)) := by simp [hkj.symm]
    have huniv : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      simp [Finset.card_insert_of_notMem, hi, hj]
    have hsum : ∑ l, u l = 0 := hs
    rw [← huniv, Finset.sum_insert hi, Finset.sum_insert hj, Finset.sum_singleton,
      ← add_assoc] at hsum
    exact add_eq_zero_iff_eq_neg'.mp hsum
  -- The relation forces every other entry to be nonzero and in the span of the pair.
  have hux (k : Fin 3) : u k ≠ 0 := by
    by_cases hki : k = i
    · simpa [hki] using hui
    by_cases hkj : k = j
    · simpa [hkj] using huj
    intro h
    have hneg : u i = -u j :=
      add_eq_zero_iff_eq_neg.mp (neg_eq_zero.mp ((hthird k hki hkj).symm.trans h))
    exact hnotScalar (-1) (by simpa using hneg.symm)
  have hx (k : Fin 3) : x k ≠ 0 := by
    intro h
    exact hux k (by simp [u, h, hn₀.ne'])
  let W := Submodule.span K ({u i, u j} : Set F)
  have hi : u i ∈ W := Submodule.subset_span (by simp)
  have hj : u j ∈ W := Submodule.subset_span (by simp)
  have hspan : Submodule.span K (Set.range u) = W := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      by_cases hki : k = i
      · simpa [hki] using hi
      by_cases hkj : k = j
      · simpa [hkj] using hj
      rw [hthird k hki hkj]
      exact W.neg_mem (W.add_mem hi hj)
    · exact Set.pair_subset (Submodule.subset_span (Set.mem_range_self i))
        (Submodule.subset_span (Set.mem_range_self j))
  have hrank : Module.finrank K (Submodule.span K (Set.range u)) = 2 := by
    have hv : LinearIndependent K ![u i, u j] := linearIndependent_fin2.mpr ⟨huj, hnotScalar⟩
    have hr := finrank_span_eq_card hv
    rw [show Set.range ![u i, u j] = {u i, u j} from
      Matrix.range_cons_cons_empty _ _ _] at hr
    rw [hspan]
    exact hr
  obtain ⟨_, hpos, hpower⟩ := coordinate_divisors (K := K) x hx
  obtain ⟨hheight, hz⟩ := hpower n hn₀ a
  have hpos' := (hpos ⟨i, j, hnc⟩).1
  -- The refined bound counts the supports of the three coordinate divisors separately.
  let z (k : Fin 3) : ℤ := Set.ncard {P : Place K F | ∃ l, P.ord (u l) < P.ord (u k)}
  have hb : deg (lineDiv K u) ≤ 2 * ((genus K F : ℤ) - 1) + ∑ k, z k :=
    hbound u hux hs hrank
  rw [show lineDiv K u = n • lineDiv K x from hheight, map_nsmul, Int.nsmul_eq_mul,
    Fin.sum_univ_three] at hb
  have hle : (n : ℤ) * deg (lineDiv K x) ≤ 3 * deg (lineDiv K x) := by
    have hz₀ : z 0 ≤ deg (lineDiv K x) := hz 0
    have hz₁ : z 1 ≤ deg (lineDiv K x) := hz 1
    have hz₂ : z 2 ≤ deg (lineDiv K x) := hz 2
    omega
  have hn' : (3 : ℤ) < n := by omega
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right hn' hpos')

/-- In the rank-three refined estimate for signed powers, each coordinate contributes
at most the original tuple's height to the zero count. -/
theorem four_power_bound_of_refined_estimate {K F : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [IsCurve K F]
    {n : ℕ} (hn : 0 < n) (a : Fin 4 → Kˣ) (x : Fin 4 → F) (hx : ∀ i, x i ≠ 0)
    (hb : let u := fun i ↦ algebraMap K F (a i : K) * x i ^ n
      deg (lineDiv K u) ≤ 2 * (3 * ((genus K F : ℤ) - 1) +
        ∑ j, ({P : Place K F | ∃ i, P.ord (u i) < P.ord (u j)}.ncard : ℤ))) :
    ((n : ℤ) - 8) * deg (lineDiv K x) ≤ 6 * ((genus K F : ℤ) - 1) := by
  let H := lineDiv K x
  let u := fun i ↦ algebraMap K F (a i : K) * x i ^ n
  let z (j : Fin 4) := ({P : Place K F | ∃ i, P.ord (u i) < P.ord (u j)}.ncard : ℤ)
  obtain ⟨hdiv, hz⟩ := (coordinate_divisors (K := K) x hx).2.2 n hn a
  change lineDiv K u = n • H at hdiv
  change ∀ j, z j ≤ deg H at hz
  have hzsum : ∑ j, z j ≤ 4 * deg H := by
    simpa only [Finset.card_fin, nsmul_eq_mul, Nat.cast_four] using
      Finset.sum_le_card_nsmul Finset.univ z (deg H) (fun j _ ↦ hz j)
  change deg (lineDiv K u) ≤ 2 * (3 * ((genus K F : ℤ) - 1) + ∑ j, z j) at hb
  rw [hdiv, map_nsmul, nsmul_eq_mul] at hb
  change ((n : ℤ) - 8) * deg H ≤ _
  rw [sub_mul]
  linarith only [hb, hzsum]

end AbcDConjecture.Plane
