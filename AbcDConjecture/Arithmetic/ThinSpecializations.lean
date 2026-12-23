/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Identities.RootCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.BinaryHeight
import AbcDConjecture.Arithmetic.BinarySupport
import AbcDConjecture.Arithmetic.BinaryThin
import AbcDConjecture.Arithmetic.PrimitiveScaling
import all AbcDConjecture.Arithmetic.Relation
import all AbcDConjecture.Identities.RootCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Tactic.FinCases

/-! # Primitive specializations of polynomial relations above the radical slope -/

namespace AbcDConjecture.Arithmetic

open scoped BigOperators
open UniqueFactorizationMonoid

private theorem eval_homogenize_at_infinity {K : Type*} [Field K]
    (p : Polynomial K) (n : ℕ) (v : Fin 2 → K) (hv : v 1 = 0) :
    MvPolynomial.eval v (p.homogenize n) = p.coeff n * v 0 ^ n := by
  classical
  simp only [Polynomial.homogenize, map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rw [Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨k, l⟩ hkl hne
    have hsum : k + l = n := by simpa using hkl
    have hl : l ≠ 0 := by
      intro h
      subst l
      exact hne (Prod.ext (by simpa using hsum) rfl)
    simp [hv, zero_pow hl]
  · simp

private theorem primitive_mulHeight_eq_sup {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℤ) (hz : Finset.univ.gcd z = 1) :
    Height.mulHeight (fun i ↦ (z i : ℚ)) = ((Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) : ℝ) := by
  have habs : (⨆ i, |z i|) = ((Finset.univ.sup (fun i ↦ (z i).natAbs) : ℕ) : ℤ) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Finset.le_sup (f := fun j ↦ (z j).natAbs) (Finset.mem_univ i))
    · obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i ↦ (z i).natAbs)
      rw [hi, Int.natCast_natAbs]
      exact Finite.le_ciSup (fun j ↦ |z j|) i
  simpa [Function.comp_def, habs] using Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz

private theorem pair_mulHeight (s t : ℤ) (hst : s.natAbs.Coprime t.natAbs) :
    Height.mulHeight ![(s : ℚ), (t : ℚ)] = (max s.natAbs t.natAbs : ℕ) := by
  have hgcd : Finset.univ.gcd (![s, t] : Fin 2 → ℤ) = 1 := by
    rw [Finset.univ_fin2, Finset.gcd_insert, Finset.gcd_singleton]
    change gcd s (normalize t) = 1
    rw [← Int.coe_gcd, Int.gcd_eq_natAbs, ← Int.abs_eq_normalize, ← Int.natCast_natAbs,
      Int.natAbs_natCast, hst.gcd_eq_one, Nat.cast_one]
  have hcast : (fun i ↦ (((![s, t] : Fin 2 → ℤ) i) : ℚ)) = ![(s : ℚ), (t : ℚ)] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcast, primitive_mulHeight_eq_sup _ hgcd, Finset.univ_fin2, Finset.sup_insert,
    Finset.sup_singleton]
  rfl

private theorem quotient_mulHeight (s t : ℤ) (ht : t ≠ 0) :
    Height.mulHeight₁ ((s : ℚ) / (t : ℚ)) = Height.mulHeight ![(s : ℚ), (t : ℚ)] := by
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  rw [Height.mulHeight₁_eq_mulHeight]
  have heq : (t : ℚ) • ![(s : ℚ) / (t : ℚ), 1] = ![(s : ℚ), (t : ℚ)] := by
    ext i
    fin_cases i
    · change (t : ℚ) * ((s : ℚ) / (t : ℚ)) = s
      rw [mul_div_cancel₀ _ htq]
    · simp
  rw [← heq, Height.mulHeight_smul_eq_mulHeight _ htq]

private theorem exists_growth_threshold {a A c C : ℝ} {e D : ℕ}
    (hc : 0 < c) (hA : 0 < A) (hslope : a * (e : ℝ) < (D : ℝ)) :
    ∃ B : ℕ, ∀ M : ℕ, B < M →
      max C 1 * (A * (M : ℝ) ^ e) ^ a < c * (M : ℝ) ^ D := by
  let δ : ℝ := (D : ℝ) - a * (e : ℝ)
  let K : ℝ := max C 1 * A ^ a
  have hδ : 0 < δ := sub_pos.mpr hslope
  have hK : 0 < K := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) (by positivity)
  obtain ⟨B, hB⟩ := exists_nat_gt ((K / c) ^ δ⁻¹)
  refine ⟨B, fun M hM ↦ ?_⟩
  have hMpos : 0 < (M : ℝ) := by exact_mod_cast (Nat.zero_le B).trans_lt hM
  have hM' : (K / c) ^ δ⁻¹ < (M : ℝ) := hB.trans (by exact_mod_cast hM)
  have h := (Real.rpow_inv_lt_iff_of_pos (div_nonneg hK.le hc.le) hMpos.le hδ).mp hM'
  change K / c < (M : ℝ) ^ ((D : ℝ) - a * (e : ℝ)) at h
  rw [Real.rpow_sub hMpos, Real.rpow_natCast] at h
  have h' := (lt_div_iff₀ (Real.rpow_pos_of_pos hMpos _)).mp h
  have h'' := mul_lt_mul_of_pos_left h' hc
  calc
    max C 1 * (A * (M : ℝ) ^ e) ^ a = K * (M : ℝ) ^ (a * (e : ℝ)) := by
      rw [Real.mul_rpow hA.le (by positivity), mul_comm a, Real.rpow_mul hMpos.le,
        Real.rpow_natCast, ← mul_assoc]
    _ < c * (M : ℝ) ^ D := by
      rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at h''

/-- Above the critical slope there are primitive specializations violating any proposed
constant, even after removing the zeroes of a nonzero polynomial in the parameter. -/
public theorem exists_thin_specialization
    {ι : Type*} [Fintype ι] (x : ι → Polynomial ℤ)
    (hrel : IsNonconstantPolynomialRelation
      (fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ)))) {a : ℝ} (ha : 0 ≤ a)
    (hslope : a * ((geometricRootCount
      (fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ))) : ℝ) - 2) <
      (maxCoordinateDegree x : ℝ)) (Q : Polynomial ℚ) (hQ : Q ≠ 0) (C : ℝ) :
    ∃ (r u : ℚ) (z : ι → ℤ), Q.eval r ≠ 0 ∧ u ≠ 0 ∧ IsPrimitiveRelation Finset.univ z ∧
      (∀ i, ((x i).map (Int.castRingHom ℚ)).eval r = u * (z i : ℚ)) ∧
      C * ((radical (∏ i, (z i).natAbs) : ℕ) : ℝ) ^ a <
        (Finset.univ.sup fun i ↦ (z i).natAbs : ℕ) := by
  classical
  let N := geometricRootCount (fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ)))
  let D := maxCoordinateDegree x
  let p := fun i ↦ (x i).map (Int.castRingHom ℚ)
  let b := fun i ↦ (p i).homogenize D
  have : Nonempty ι := by
    obtain ⟨i, _⟩ := hrel.2.2.1 0
    exact ⟨i⟩
  have hdeg (i : ι) : (x i).natDegree ≤ D :=
    Finset.le_sup (f := fun j ↦ (x j).natDegree) (Finset.mem_univ i)
  have hpdeg (i : ι) : (p i).natDegree ≤ D := by
    change ((x i).map (Int.castRingHom ℚ)).natDegree ≤ D
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    exact hdeg i
  -- The two projective charts exclude common zeros of the homogenizations.
  have hbase (v : Fin 2 → AlgebraicClosure ℚ) (hv : v ≠ 0) :
      ∃ i, MvPolynomial.aeval v (b i) ≠ 0 := by
    let q := fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ))
    have hqdeg (i : ι) : (q i).natDegree = (x i).natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
    have hcomp : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
        Int.castRingHom (AlgebraicClosure ℚ) := by
      ext n
      simp
    have hev (i : ι) : MvPolynomial.aeval v (b i) =
        MvPolynomial.eval v ((q i).homogenize D) := by
      change MvPolynomial.aeval v (((x i).map (Int.castRingHom ℚ)).homogenize D) = _
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map,
        ← Polynomial.homogenize_map, Polynomial.map_map, hcomp]
    by_cases hv₁ : v 1 = 0
    · have hv₀ : v 0 ≠ 0 := by
        intro h
        apply hv
        funext j
        fin_cases j
        · exact h
        · exact hv₁
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i ↦ (x i).natDegree)
      have htop : D = (q i).natDegree := hi.trans (hqdeg i).symm
      refine ⟨i, ?_⟩
      rw [hev, eval_homogenize_at_infinity _ _ _ hv₁, htop, Polynomial.coeff_natDegree]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hrel.1 i)) (pow_ne_zero _ hv₀)
    · obtain ⟨i, hi⟩ := hrel.2.2.1 (v 0 / v 1)
      refine ⟨i, ?_⟩
      rw [hev, Polynomial.eval_homogenize ((hqdeg i).le.trans (hdeg i)) v hv₁]
      exact mul_ne_zero hi (pow_ne_zero _ hv₁)
  obtain ⟨c, hc, hheight⟩ := exists_mulHeight_lower b
    (fun i ↦ (p i).isHomogeneous_homogenize) hbase
  obtain ⟨hN, f, c₁, hf, hsep, hlow, hhigh, hc₁, hsupport⟩ :=
    exists_reduced_binary_support x hrel
  obtain ⟨c₂, hc₂, hthin⟩ := exists_thin_binary_values f hf hsep N hN hlow hhigh
  let A : ℝ := ((c₁ * c₂ : ℕ) : ℝ)
  have hA : 0 < A := Nat.cast_pos.mpr (Nat.mul_pos hc₁ hc₂)
  have hslope' : a * ((N - 2 : ℕ) : ℝ) < (D : ℝ) := by
    rw [Nat.cast_sub hN, Nat.cast_ofNat]
    exact hslope
  obtain ⟨B, hB⟩ := exists_growth_threshold (C := C) hc hA hslope'
  -- The height of a reduced pair equals the height of its quotient, so the finite
  -- set of excluded quotients gives one additional bound on the pair's size.
  let S := Q.roots.toFinset
  let BQ := S.sup (fun q ↦ max q.num.natAbs q.den)
  obtain ⟨s, t, hst, ht, hM, hF, hthinF⟩ := hthin (max B BQ)
  let M := max s.natAbs t.natAbs
  let r : ℚ := (s : ℚ) / (t : ℚ)
  let v : Fin 2 → ℚ := ![(s : ℚ), (t : ℚ)]
  have hvh : Height.mulHeight v = (M : ℝ) := pair_mulHeight s t hst
  have hQr : Q.eval r ≠ 0 := by
    intro h
    have hr : r ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr h)
    have hrH := Finset.le_sup (f := fun q : ℚ ↦ max q.num.natAbs q.den) hr
    have hEq : (M : ℝ) = (max r.num.natAbs r.den : ℕ) := by
      rw [← hvh, ← quotient_mulHeight s t ht, Rat.mulHeight₁_eq_max]
    have hle : M ≤ BQ := (Nat.cast_le (α := ℝ)).mp (hEq.le.trans (by exact_mod_cast hrH))
    exact (not_lt_of_ge hle) ((le_max_right B BQ).trans_lt hM)
  let y := fun i ↦ MvPolynomial.eval ![s, t] ((x i).homogenize D)
  obtain ⟨hy, hyR⟩ := hsupport s t ht hF
  change ∀ i, y i ≠ 0 at hy
  obtain ⟨g, z, hg, hgz, hzgcd⟩ := exists_primitive_scaling y (by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact hy i (congrFun h i))
  have hz (i : ι) : z i ≠ 0 := by
    intro h
    exact hy i (by rw [hgz, h, mul_zero])
  have hxsum : ∑ i, x i = 0 := by
    apply Polynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ)) Int.cast_injective
    change (Polynomial.mapRingHom _) (∑ i, x i) = (Polynomial.mapRingHom _) 0
    rw [map_sum, map_zero]
    exact hrel.2.1
  have hysum : ∑ i, y i = 0 := by
    change (∑ i, MvPolynomial.eval ![s, t] ((x i).homogenize D)) = 0
    rw [← map_sum, ← Polynomial.homogenize_finsetSum, hxsum, Polynomial.homogenize_zero,
      map_zero]
  have hzsum : ∑ i, z i = 0 := by
    have hh : g * ∑ i, z i = 0 := by
      rw [Finset.mul_sum, ← hysum]
      simp only [hgz]
    exact (mul_eq_zero.mp hh).resolve_left hg.ne'
  have htq : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hycast (i : ι) : MvPolynomial.eval v (b i) = (y i : ℚ) := by
    have hcoords : (Int.castRingHom ℚ) ∘ (![s, t] : Fin 2 → ℤ) = v := by
      ext j
      fin_cases j <;> rfl
    change _ = (Int.castRingHom ℚ) (MvPolynomial.eval ![s, t] ((x i).homogenize D))
    rw [MvPolynomial.map_eval, hcoords, ← Polynomial.homogenize_map]
  have heval (i : ι) : (p i).eval r = ((g : ℚ) / (t : ℚ) ^ D) * (z i : ℚ) := by
    have hh := hycast i
    change MvPolynomial.eval v ((p i).homogenize D) = _ at hh
    rw [Polynomial.eval_homogenize (hpdeg i) v htq, hgz, Int.cast_mul] at hh
    change (p i).eval r * (t : ℚ) ^ D = (g : ℚ) * (z i : ℚ) at hh
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ htq)]
    exact hh
  have hzheight : c * (M : ℝ) ^ D ≤ (Finset.univ.sup fun i ↦ (z i).natAbs : ℕ) := by
    have hvec : (fun i ↦ MvPolynomial.eval v (b i)) = (g : ℚ) • (fun i ↦ (z i : ℚ)) := by
      funext i
      rw [hycast, hgz, Int.cast_mul]
      rfl
    have hh := hheight v
    rwa [hvh, hvec, Height.mulHeight_smul_eq_mulHeight _ hgq,
      primitive_mulHeight_eq_sup z hzgcd] at hh
  have hrad : radical (∏ i, (z i).natAbs) ≤ (c₁ * c₂) * M ^ (N - 2) := by
    have hdvd : (∏ i, (z i).natAbs) ∣ (∏ i, (y i).natAbs) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro i _
      rw [hgz, Int.natAbs_mul]
      exact dvd_mul_left _ _
    have hynz : (∏ i, (y i).natAbs) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Int.natAbs_ne_zero.mpr (hy i))
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero radical_ne_zero)
      (radical_dvd_radical hdvd hynz)).trans
        (hyR.trans (by simpa only [mul_assoc] using Nat.mul_le_mul_left c₁ hthinF))
  have hrad' : ((radical (∏ i, (z i).natAbs) : ℕ) : ℝ) ≤ A * (M : ℝ) ^ (N - 2) := by
    dsimp only [A]
    exact_mod_cast hrad
  refine ⟨r, (g : ℚ) / (t : ℚ) ^ D, z, hQr, div_ne_zero hgq (pow_ne_zero _ htq),
    ⟨fun i _ ↦ hz i, hzsum, hzgcd⟩, heval, ?_⟩
  calc
    C * ((radical (∏ i, (z i).natAbs) : ℕ) : ℝ) ^ a ≤
        max C 1 * ((radical (∏ i, (z i).natAbs) : ℕ) : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 1 * (A * (M : ℝ) ^ (N - 2)) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad' ha)
        (zero_le_one.trans (le_max_right _ _))
    _ < c * (M : ℝ) ^ D := hB M ((le_max_left B BQ).trans_lt hM)
    _ ≤ _ := hzheight

end AbcDConjecture.Arithmetic
