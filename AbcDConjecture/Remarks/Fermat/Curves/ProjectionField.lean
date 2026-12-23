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
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Function field of the diagonal plane image of a Fermat projection -/

public section

namespace AbcDConjecture.Plane

open Polynomial IntermediateField Vojta.Unbounded.Four
open scoped IntermediateField Polynomial

variable {K F : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]

/-- The equation of the chart `Z = 1` on `Y^n = B * X^n + A * Z^n`, as a monic
polynomial in `Y` with coefficients in `K[X]`. -/
@[expose] noncomputable def diagonalChartEquation (n : ℕ) (A B : K) : K[X][X] :=
  X ^ n - C (C B * X ^ n + C A)

/-- A root of `B * X^n + A` is simple. Eisenstein at this root proves irreducibility of
`Y^n - (B * X^n + A)` over the polynomial ring. -/
theorem diagonalChartEquation_irreducible {n : ℕ} (hn : 0 < n) {A B : K}
    (hA : A ≠ 0) (hB : B ≠ 0) : Irreducible (diagonalChartEquation n A B) := by
  let G : K[X] := C B * X ^ n + C A
  have hGn : G.natDegree = n := by
    rw [show G = C B * (X ^ n + C (A / B)) from by
      rw [mul_add, ← map_mul, mul_div_cancel₀ _ hB],
      natDegree_C_mul hB, natDegree_X_pow_add_C]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root G
    (natDegree_pos_iff_degree_pos.mp (hGn.symm ▸ hn)).ne'
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact hA (by simpa [G, IsRoot, hn.ne'] using hr)
  have hsimple : ¬ (X - C r) ^ 2 ∣ G := by
    rintro ⟨q, hq⟩
    have hd : G.derivative.eval r ≠ 0 := by
      simp [G, derivative_mul, derivative_X_pow, mul_ne_zero hB
        (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hr₀))]
    apply hd
    rw [hq, pow_two, derivative_mul, derivative_mul]
    simp
  let f := diagonalChartEquation n A B
  let I : Ideal K[X] := Ideal.span {X - C r}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime (prime_X_sub_C r)
  have hmonic : f.Monic := monic_X_pow_sub_C G hn.ne'
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_C
  have hc₀ : f.coeff 0 = -G := by
    change (X ^ n - C G).coeff 0 = -G
    rw [coeff_sub, coeff_C_zero, coeff_X_pow, ite_eq_right hn.ne'.symm, zero_sub]
  have hdiv : X - C r ∣ G := by
    have h := X_sub_C_dvd_sub_C_eval (p := G) (a := r)
    rw [show G.eval r = 0 from hr, map_zero, sub_zero] at h
    exact h
  have hE : f.IsEisensteinAt I := by
    apply hmonic.isEisensteinAt_of_mem_of_notMem hI.ne_top
    · intro j hj
      rw [hdeg] at hj
      by_cases hj₀ : j = 0
      · subst j
        change f.coeff 0 ∈ Ideal.span {X - C r}
        rwa [hc₀, Ideal.mem_span_singleton, dvd_neg]
      · change (X ^ n - C G).coeff j ∈ I
        rw [coeff_sub, coeff_C, ite_eq_right hj₀, coeff_X_pow, ite_eq_right hj.ne, sub_zero]
        exact I.zero_mem
    · change f.coeff 0 ∉ (Ideal.span {X - C r}) ^ 2
      rwa [hc₀, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
  exact hE.irreducible hI hmonic.isPrimitive (hdeg.symm ▸ hn)

private theorem diagonalChart_minpoly {n : ℕ} (hn : 0 < n) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    {t y : F} (ht : Nonconstant K t)
    (he : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A) :
    minpoly K⟮t⟯ y = (diagonalChartEquation n A B).map
      (aeval (AdjoinSimple.gen K t)).toRingHom := by
  let R := K⟮t⟯
  let e := RatFunc.algEquivOfTranscendental t ht.transcendental
  let g := (diagonalChartEquation n A B).map (algebraMap K[X] (RatFunc K))
  let p : R[X] := X ^ n - C (algebraMap K R B * AdjoinSimple.gen K t ^ n + algebraMap K R A)
  have hg : Irreducible g :=
    ((monic_X_pow_sub_C _ hn.ne').irreducible_iff_irreducible_map_fraction_map).mp
      (diagonalChartEquation_irreducible hn hA hB)
  have hmap : g.map e.toRingHom = (diagonalChartEquation n A B).map
      (aeval (AdjoinSimple.gen K t)).toRingHom := by
    have hmap' (q : K[X]) : e (algebraMap K[X] (RatFunc K) q) = aeval (AdjoinSimple.gen K t) q := by
      exact e.toEquiv.eq_symm_apply.mp (RatFunc.algEquivOfTranscendental_symm_aeval _ _ _).symm
    dsimp only [g]
    rw [Polynomial.map_map, show e.toRingHom.comp (algebraMap K[X] (RatFunc K)) =
      (aeval (AdjoinSimple.gen K t)).toRingHom from RingHom.ext hmap']
  have hpmap : (diagonalChartEquation n A B).map (aeval (AdjoinSimple.gen K t)).toRingHom = p := by
    simp only [p, diagonalChartEquation, Polynomial.map_sub, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_add, map_mul, map_pow]
    change X ^ n - (C (aeval (AdjoinSimple.gen K t) (C B)) *
      C (aeval (AdjoinSimple.gen K t) X) ^ n + C (aeval (AdjoinSimple.gen K t) (C A))) = _
    rw [aeval_C, aeval_C, aeval_X]
  have hp : Irreducible p := (hmap.trans hpmap) ▸ hg.map (Polynomial.mapAlgEquiv e)
  have hy : aeval y p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, aeval_C, map_add, map_mul,
      ← IsScalarTower.algebraMap_apply]
    exact sub_eq_zero.mpr he
  rw [hpmap]
  exact (minpoly.eq_of_irreducible_of_monic hp hy (monic_X_pow_sub_C _ hn.ne')).symm

/-- The degree of the diagonal plane chart's function field over `K(X)`, when embedded
in an extension by sending the chart coordinates to `t` and `y`. -/
theorem diagonalChart_finrank {n : ℕ} (hn : 0 < n) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    {t y : F} (ht : Nonconstant K t)
    (he : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A) :
    Module.finrank K⟮t⟯ K⟮t⟯⟮y⟯ = n := by
  have hm := diagonalChart_minpoly hn hA hB ht he
  have hmonic : (diagonalChartEquation n A B).Monic := monic_X_pow_sub_C _ hn.ne'
  have hi : IsIntegral K⟮t⟯ y := ⟨_, hm.symm ▸ hmonic.map _, minpoly.aeval _ _⟩
  rw [IntermediateField.adjoin.finrank hi, hm, hmonic.natDegree_map]
  exact natDegree_X_pow_sub_C

/-- The actual field of fractions of the plane chart embeds by the prescribed ratios,
with image precisely the field they generate. The equivalence identifies both coordinates. -/
theorem diagonalChart_fractionField {n : ℕ} (hn : 0 < n) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0)
    {t y : F} (ht : Nonconstant K t)
    (he : y ^ n = algebraMap K F B * t ^ n + algebraMap K F A) :
    let q := diagonalChartEquation n A B
    let Q := AdjoinRoot q
    let L := IntermediateField.adjoin K ({t, y} : Set F)
    ∃ e : FractionRing Q ≃ₐ[K] L,
      (e (algebraMap Q (FractionRing Q) (AdjoinRoot.of q X)) : F) = t ∧
      (e (algebraMap Q (FractionRing Q) (AdjoinRoot.root q)) : F) = y := by
  classical
  let q := diagonalChartEquation n A B
  let Q := AdjoinRoot q
  let L := IntermediateField.adjoin K ({t, y} : Set F)
  let f : K[X] →ₐ[K] F := aeval t
  let ψ : K[X] →ₐ[K] K⟮t⟯ := aeval (AdjoinSimple.gen K t)
  have hf : K⟮t⟯.val.comp ψ = f := (aeval_algHom K⟮t⟯.val _).symm
  have hψ : Function.Injective ψ := by
    have h := transcendental_iff_injective.mp ht.transcendental
    intro p r hpr
    apply h
    change f p = f r
    rw [← hf, AlgHom.comp_apply, AlgHom.comp_apply, hpr]
  have hz : q.eval₂ (f : K[X] →+* F) y = 0 := by
    change eval₂ f.toRingHom y (X ^ n - C (C B * X ^ n + C A)) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change y ^ n - f (C B * X ^ n + C A) = 0
    simpa only [f, map_add, map_mul, map_pow, aeval_C, aeval_X] using sub_eq_zero.mpr he
  let φ : Q →ₐ[K] F := AdjoinRoot.liftAlgHom q f y hz
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).mpr ?_
    intro x hx
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    change g.eval₂ (f : K[X] →+* F) y = 0 at hx
    have hx' : aeval y (g.map ψ.toRingHom) = 0 := by
      rw [aeval_def, eval₂_map]
      change g.eval₂ (K⟮t⟯.val.comp ψ).toRingHom y = 0
      rwa [hf]
    have hd := minpoly.dvd K⟮t⟯ y hx'
    rw [diagonalChart_minpoly hn hA hB ht he] at hd
    exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.map_dvd_map _ hψ
      (monic_X_pow_sub_C _ hn.ne')).mp hd)
  let : (Ideal.span {q}).IsPrime := Ideal.isPrime_span_singleton_of_prime
    (diagonalChartEquation_irreducible hn hA hB).prime
  let : IsDomain Q := inferInstanceAs (IsDomain (K[X][X] ⧸ Ideal.span {q}))
  let e₀ : FractionRing Q →ₐ[K] F := IsFractionRing.liftAlgHom hφ
  have he₀ (g : Q) : e₀ (algebraMap Q (FractionRing Q) g) = φ g :=
    IsFractionRing.lift_algebraMap hφ g
  have het : e₀ (algebraMap Q (FractionRing Q) (AdjoinRoot.of q X)) = t := by
    rw [he₀]
    exact (AdjoinRoot.liftAlgHom_of q f y hz X).trans (aeval_X (R := K) t)
  have hey : e₀ (algebraMap Q (FractionRing Q) (AdjoinRoot.root q)) = y := by
    rw [he₀]
    exact AdjoinRoot.liftAlgHom_root q f y hz
  have htL : t ∈ L := subset_adjoin K _ (by simp)
  have hyL : y ∈ L := subset_adjoin K _ (by simp)
  have hmem (x : Q) : φ x ∈ L := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    let t' : L := ⟨t, htL⟩
    let y' : L := ⟨y, hyL⟩
    have hval : L.val (g.eval₂ (aeval t').toRingHom y') = φ (AdjoinRoot.mk q g) := by
      change L.val (g.eval₂ (aeval t').toRingHom y') = g.eval₂ (f : K[X] →+* F) y
      rw [show L.val (g.eval₂ (aeval t').toRingHom y') =
        g.eval₂ (L.val.toRingHom.comp (aeval t').toRingHom) y from
          hom_eval₂ g (aeval t').toRingHom L.val.toRingHom y']
      congr 1
      exact congrArg AlgHom.toRingHom (aeval_algHom L.val t').symm
    rw [← hval]
    exact (g.eval₂ (aeval t').toRingHom y').property
  have hL : e₀.fieldRange = L := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨p, r, _, rfl⟩ := IsFractionRing.div_surjective Q x
      rw [map_div₀]
      change e₀ (algebraMap Q (FractionRing Q) p) / e₀ (algebraMap Q (FractionRing Q) r) ∈ L
      rw [he₀, he₀]
      exact L.div_mem (hmem p) (hmem r)
    · apply adjoin_le_iff.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨_, het⟩
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨_, hey⟩
  let e₁ : FractionRing Q ≃ₐ[K] e₀.fieldRange := AlgEquiv.ofInjectiveField e₀
  let e := e₁.trans (IntermediateField.equivOfEq hL)
  exact ⟨e, het, hey⟩

end AbcDConjecture.Plane
