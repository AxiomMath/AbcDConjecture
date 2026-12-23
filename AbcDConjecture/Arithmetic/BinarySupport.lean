/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.RootCount
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Radical.NatInt
import all AbcDConjecture.Identities.RootCount
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Divisibility.Hom
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-! # A squarefree binary form detecting the primes of a polynomial identity -/

namespace AbcDConjecture.Arithmetic

open Polynomial UniqueFactorizationMonoid

private theorem two_le_geometricRootCount {ι K : Type*} [Fintype ι] [Field K]
    [IsAlgClosed K] (z : ι → Polynomial K) (hrel : IsNonconstantPolynomialRelation z) :
    2 ≤ geometricRootCount z := by
  classical
  let P := ∏ i, z i
  let S := P.roots.toFinset
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hrel.1 i
  have hmem {a : K} {i : ι} (ha : (z i).eval a = 0) : a ∈ S := by
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hP).mpr
    change P.eval a = 0
    have hd := map_dvd (evalRingHom a) (Finset.dvd_prod_of_mem z (Finset.mem_univ i))
    rw [show evalRingHom a (z i) = 0 from ha, zero_dvd_iff] at hd
    exact hd
  have hi : ∃ i, 0 < (z i).natDegree := by
    by_contra! h
    apply hrel.2.2.2
    exact ⟨1, fun i ↦ ⟨(z i).coeff 0, by simpa using eq_C_of_natDegree_le_zero (h i)⟩⟩
  obtain ⟨i, hi⟩ := hi
  have hiRoots : 0 < (z i).roots.card := by rwa [IsAlgClosed.card_roots_eq_natDegree]
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hiRoots
  have haS := hmem (isRoot_of_mem_roots ha)
  change 2 ≤ S.card + (if ∃ j, (z j).natDegree < maxCoordinateDegree z then 1 else 0)
  by_cases hS : 2 ≤ S.card
  · exact hS.trans (Nat.le_add_right ..)
  -- If `a` is the sole finite mark, a coordinate not vanishing at `a` is constant.
  have hcard : S.card ≤ 1 := by omega
  obtain ⟨j, hj⟩ := hrel.2.2.1 a
  have hjRoots : (z j).roots = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro b hb
    have hba := Finset.card_le_one_iff.mp hcard (hmem (isRoot_of_mem_roots hb)) haS
    subst b
    exact hj (isRoot_of_mem_roots hb)
  have hjDegree : (z j).natDegree = 0 := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, hjRoots, Multiset.card_zero]
  have hdeg : (z i).natDegree ≤ maxCoordinateDegree z :=
    Finset.le_sup (f := fun j ↦ (z j).natDegree) (Finset.mem_univ i)
  rw [ite_eq_left ⟨j, by omega⟩]
  have := Finset.card_pos.mpr ⟨a, haS⟩
  omega

private theorem separable_map_radical_of_primitive {g : Polynomial ℤ} (hg : g.IsPrimitive) :
    ((radical g).map (Int.castRingHom ℚ)).Separable := by
  classical
  have hirr {p : Polynomial ℤ} (hp : p ∈ primeFactors g) : Irreducible p :=
    irreducible_of_normalized_factor p (mem_primeFactors.mp hp)
  have hprim {p : Polynomial ℤ} (hp : p ∈ primeFactors g) : p.IsPrimitive :=
    isPrimitive_of_dvd hg (dvd_of_mem_normalizedFactors (mem_primeFactors.mp hp))
  have hmap {p : Polynomial ℤ} (hp : p ∈ primeFactors g) :
      Irreducible (p.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hprim hp)).mp (hirr hp)
  rw [radical]
  change ((mapRingHom (Int.castRingHom ℚ)) (∏ p ∈ primeFactors g, p)).Separable
  rw [map_prod]
  refine separable_prod' (fun p hp q hq hpq ↦ ?_) (fun p hp ↦ (hmap hp).separable)
  apply (hmap hp).coprime_iff_not_dvd.mpr
  intro hd
  have hpqd : p ∣ q := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast p q (hprim hp)).mpr hd
  exact hpq (normalizedFactors_eq_of_dvd g p (mem_primeFactors.mp hp) q
    (mem_primeFactors.mp hq) hpqd)

private theorem roots_toFinset_map_radical_primPart [DecidableEq (AlgebraicClosure ℚ)]
    (P : Polynomial ℤ) (hP : P ≠ 0) :
    let k := Int.castRingHom (AlgebraicClosure ℚ)
    (P.map k).roots.toFinset = ((radical P.primPart).map k).roots.toFinset := by
  classical
  intro k
  have hk : Function.Injective k := Int.cast_injective
  let g := P.primPart
  let f := radical g
  have hf : f ≠ 0 := radical_ne_zero
  have hfg : f ∣ g := radical_dvd_self
  obtain ⟨m, hgf⟩ := exists_dvd_radical_self_pow P.primPart_ne_zero
  have hc : P.content ≠ 0 := fun hc ↦ hP (content_eq_zero_iff.mp hc)
  ext a
  let e := (evalRingHom a).comp (mapRingHom k)
  have heC : e (C P.content) = k P.content := by simp [e]
  have hPe : e P = k P.content * e g := calc
    e P = e (C P.content * g) := congrArg e P.eq_C_content_mul_primPart
    _ = k P.content * e g := by rw [map_mul, heC]
  have hfg' : e f ∣ e g := map_dvd e hfg
  have hgf' : e g ∣ e f ^ m := by simpa only [map_pow] using map_dvd e hgf
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
    mem_roots ((Polynomial.map_ne_zero_iff hk).mpr hP),
    mem_roots ((Polynomial.map_ne_zero_iff hk).mpr hf)]
  change e P = 0 ↔ e f = 0
  rw [hPe, mul_eq_zero, or_iff_right (fun h ↦ hc (hk (by simpa using h)))]
  constructor
  · intro h
    rw [h, zero_dvd_iff] at hgf'
    by_contra hne
    exact pow_ne_zero m hne hgf'
  · intro h
    rwa [h, zero_dvd_iff] at hfg'

private theorem homogenize_add_degree (p : Polynomial ℤ) {d : ℕ} (hd : p.natDegree ≤ d)
    (e : ℕ) : p.homogenize (d + e) = p.homogenize d * MvPolynomial.X 1 ^ e := by
  simpa only [mul_one, homogenize_one] using
    (homogenize_mul p 1 hd (show (1 : Polynomial ℤ).natDegree ≤ e by simp))

private theorem homogenize_natDegree_pow {p : Polynomial ℤ} (hp : p ≠ 0) (m : ℕ) :
    (p ^ m).homogenize (p ^ m).natDegree = p.homogenize p.natDegree ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, natDegree_mul (pow_ne_zero _ hp) hp,
      homogenize_mul _ _ le_rfl le_rfl, ih, pow_succ]

/-- The reduced product, homogenized to the number of distinct geometric marks, bounds
all the coordinate primes up to the constant content. -/
public theorem exists_reduced_binary_support
    {ι : Type*} [Fintype ι] (x : ι → Polynomial ℤ)
    (hrel : IsNonconstantPolynomialRelation
      (fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ)))) :
    let N := geometricRootCount (fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ)))
    let D := maxCoordinateDegree x
    2 ≤ N ∧ ∃ (f : Polynomial ℤ) (c : ℕ), f ≠ 0 ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ N ∧ N ≤ f.natDegree + 1 ∧
      0 < c ∧ ∀ s t : ℤ, t ≠ 0 →
        let F := MvPolynomial.eval ![s, t] (f.homogenize N)
        let y := fun i ↦ MvPolynomial.eval ![s, t] ((x i).homogenize D)
        F ≠ 0 → (∀ i, y i ≠ 0) ∧ radical (∏ i, (y i).natAbs) ≤ c * radical F.natAbs := by
  classical
  intro N D
  let k := Int.castRingHom (AlgebraicClosure ℚ)
  let z := fun i ↦ (x i).map k
  let P := ∏ i, x i
  let g := P.primPart
  let f := radical g
  have hk : Function.Injective k := Int.cast_injective
  have hx (i : ι) : x i ≠ 0 := by
    intro h
    exact hrel.1 i (by simp [h])
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
  have hc : P.content ≠ 0 := fun hc ↦ hP (content_eq_zero_iff.mp hc)
  have hf : f ≠ 0 := radical_ne_zero
  have hsep : (f.map (Int.castRingHom ℚ)).Separable :=
    separable_map_radical_of_primitive P.isPrimitive_primPart
  have hsepK : (f.map k).Separable := by
    have h := hsep.map (f := algebraMap ℚ (AlgebraicClosure ℚ))
    simpa only [Polynomial.map_map, RingHom.eq_intCast'] using h
  have hzprod : ∏ i, z i = P.map k := by
    exact (map_prod (mapRingHom k) x Finset.univ).symm
  have hroots : (∏ i, z i).roots.toFinset.card = f.natDegree := by
    rw [hzprod, roots_toFinset_map_radical_primPart P hP,
      Multiset.toFinset_card_of_nodup (nodup_roots hsepK),
      IsAlgClosed.card_roots_map_eq_natDegree_of_injective f hk]
  have hdeg (i : ι) : (x i).natDegree ≤ D :=
    Finset.le_sup (f := fun j ↦ (x j).natDegree) (Finset.mem_univ i)
  have hzdeg (i : ι) : (z i).natDegree = (x i).natDegree :=
    natDegree_map_eq_of_injective hk (x i)
  have hDz : maxCoordinateDegree z = D := by simp only [maxCoordinateDegree, hzdeg, D]
  let δ : ℕ := if ∃ i, (x i).natDegree < D then 1 else 0
  have hN : N = f.natDegree + δ := by
    change geometricRootCount z = f.natDegree + δ
    simp only [geometricRootCount, hroots, hzdeg, hDz, δ]
  have hδ : δ ≤ 1 := by unfold δ; split <;> omega
  refine ⟨two_le_geometricRootCount z hrel, f, P.content.natAbs, hf, hsep, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact Int.natAbs_pos.mpr hc
  intro s t ht F y hF
  let E := ∑ i, (D - (x i).natDegree)
  let ev := MvPolynomial.eval ![s, t]
  let B := ev (f.homogenize f.natDegree)
  let A := ev (g.homogenize g.natDegree)
  have hevC (a : ℤ) : ev (MvPolynomial.C a) = a := MvPolynomial.eval_C a
  have hevX : ev (MvPolynomial.X 1) = t := MvPolynomial.eval_X 1
  have hFB : F = B * t ^ δ := by
    dsimp only [F, B, ev]
    rw [hN, homogenize_add_degree f le_rfl, map_mul, map_pow, hevX]
  have hB : B ≠ 0 := left_ne_zero_of_mul (hFB ▸ hF)
  have hsum : (∑ _i : ι, D) = P.natDegree + E := by
    rw [show P.natDegree = ∑ i, (x i).natDegree from
      Polynomial.natDegree_prod Finset.univ x fun i _ ↦ hx i]
    simp only [E, ← Finset.sum_add_distrib, Nat.add_sub_of_le (hdeg _)]
  -- Homogenizing each coordinate to `D` inserts a total of `E` extra powers of `t`.
  have hProd : ∏ i, y i = P.content * (A * t ^ E) := by
    change (∏ i, ev ((x i).homogenize D)) = _
    rw [← map_prod, ← homogenize_finsetProd (fun i _ ↦ hdeg i), hsum,
      homogenize_add_degree P le_rfl]
    have hgdeg : g.natDegree = P.natDegree := P.natDegree_primPart
    have hCP : P.homogenize P.natDegree = MvPolynomial.C P.content * g.homogenize g.natDegree := by
      rw [hgdeg]
      conv_lhs => congr; rw [P.eq_C_content_mul_primPart]
      exact homogenize_C_mul ..
    rw [hCP, map_mul, map_mul, map_pow, hevC, hevX, mul_assoc]
  obtain ⟨m, hm⟩ := exists_dvd_radical_self_pow P.primPart_ne_zero
  have hAB : A ∣ B ^ m := by
    have h := homogenize_dvd (show g ∣ f ^ m from hm)
    rw [homogenize_natDegree_pow hf] at h
    simpa only [map_pow] using map_dvd ev h
  have hA : A ≠ 0 := fun h ↦ (pow_ne_zero m hB) (zero_dvd_iff.mp (h ▸ hAB))
  have hFpow : B ^ m ∣ F ^ m := by
    rw [hFB, mul_pow]
    exact dvd_mul_right ..
  have htF : t ^ E ∣ F ^ E := by
    by_cases h : ∃ i, (x i).natDegree < D
    · have hδ' : δ = 1 := ite_eq_left h
      rw [hFB, hδ', pow_one, mul_pow]
      exact dvd_mul_left ..
    · have hE : E = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt fun hi ↦ h ⟨i, hi⟩)
      simp [hE]
  have hG : A * t ^ E ≠ 0 := mul_ne_zero hA (pow_ne_zero _ ht)
  have hprod0 : (∏ i, y i) ≠ 0 := by rw [hProd]; exact mul_ne_zero hc hG
  refine ⟨fun i ↦ Finset.prod_ne_zero_iff.mp hprod0 i (Finset.mem_univ i), ?_⟩
  -- After removing the content, every prime in the evaluated product divides `F`.
  have hd : A * t ^ E ∣ F ^ (m + E) := by
    rw [pow_add]
    exact mul_dvd_mul (hAB.trans hFpow) htF
  have hd' : (A * t ^ E).natAbs ∣ F.natAbs ^ (m + E) := by
    simpa only [Int.natAbsHom_apply, Int.natAbs_pow] using map_dvd Int.natAbsHom hd
  have hrad := (radical_dvd_radical hd' (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hF))).trans
    radical_pow_dvd
  have hProdAbs := congrArg Int.natAbsHom hProd
  rw [map_prod, map_mul] at hProdAbs
  simp only [Int.natAbsHom_apply] at hProdAbs
  rw [hProdAbs]
  exact Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr hc) (Nat.radical_pos _))
    (radical_mul_dvd.trans (mul_dvd_mul radical_dvd_self hrad))

end AbcDConjecture.Arithmetic
