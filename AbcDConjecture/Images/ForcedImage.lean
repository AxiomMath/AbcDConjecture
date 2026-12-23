/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.FourTermImage
public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Galois
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Arithmetic.FourTermWeights
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Arithmetic.ThinSpecializations
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Remark 6.2: strict forcing on integral polynomial images over the rational field -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Transcendence.Arith (projectiveHeight)
open Vojta.Unbounded.Four
open scoped BigOperators

/-- Changing the model of the algebraic closure preserves the relation and its marked count. -/
private theorem map_relation_and_count {K L : Type} [Field K] [Field L] [IsAlgClosed K]
    (e : K ≃+* L) {y : Fin 4 → Polynomial K} (hy : IsNonconstantPolynomialRelation y) :
    IsNonconstantPolynomialRelation (fun i ↦ (y i).map e.toRingHom) ∧
      geometricRootCount (fun i ↦ (y i).map e.toRingHom) = geometricRootCount y := by
  classical
  have hinj := Polynomial.map_injective (f := e.toRingHom) e.injective
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i hi ↦ hy.1 i (hinj (by simpa using hi))
  · simpa only [map_sum, Polynomial.coe_mapRingHom, map_zero] using
      congrArg (Polynomial.mapRingHom e.toRingHom) hy.2.1
  · intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨i, hi⟩ := hy.2.2.1 a
    refine ⟨i, ?_⟩
    change ((y i).map e.toRingHom).eval (e.toRingHom a) ≠ 0
    rw [Polynomial.eval_map_apply]
    simpa only [map_zero] using e.toRingHom.injective.ne hi
  · rintro ⟨p, hp⟩
    obtain ⟨q, rfl⟩ := (Polynomial.mapEquiv e).surjective p
    apply hy.2.2.2
    refine ⟨q, fun i ↦ ?_⟩
    obtain ⟨b, hb⟩ := hp i
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨a, hinj (by simpa [Polynomial.mapEquiv_apply] using hb)⟩
  · have hdeg (i : Fin 4) : ((y i).map e.toRingHom).natDegree = (y i).natDegree :=
      Polynomial.natDegree_map_eq_of_injective e.injective _
    have hmax : maxCoordinateDegree (fun i ↦ (y i).map e.toRingHom) = maxCoordinateDegree y := by
      simp only [maxCoordinateDegree, hdeg]
    unfold geometricRootCount
    simp only [hmax, hdeg]
    rw [← Polynomial.map_prod,
      (IsAlgClosed.splits (∏ i, y i)).roots_map_of_injective (i := e.toRingHom) e.injective,
      Multiset.toFinset_map, Finset.card_image_of_injective _ e.toRingHom.injective]
    by_cases h : ∃ i, (y i).natDegree < maxCoordinateDegree y <;> simp [h]

/-- Clear a power of the first coordinate, uniformly for generic and specialized evaluation. -/
private theorem clear_chart (y : Fin 4 → Polynomial qbar) (p : Poly) :
    ∃ (q : Polynomial qbar) (n : ℕ), ∀ {F : Type} [Field F] [Algebra qbar F]
      (g : Polynomial qbar →ₐ[qbar] F), g (y 0) ≠ 0 →
      g q = MvPolynomial.aeval (fun i : Fin 2 ↦ g (y i.succ.castSucc) / g (y 0)) p *
        g (y 0) ^ n := by
  let S := Localization.Away (y 0)
  let f := algebraMap (Polynomial qbar) S
  let v (i : Fin 2) : S := f (y i.succ.castSucc) * IsLocalization.Away.invSelf (y 0)
  have hv (i : Fin 2) : v i * f (y 0) = f (y i.succ.castSucc) := by
    simp [v, mul_assoc, mul_comm (IsLocalization.Away.invSelf (y 0) : S) (f (y 0)),
      f, IsLocalization.Away.mul_invSelf]
  obtain ⟨n, q, hq⟩ := IsLocalization.Away.surj (y 0) (MvPolynomial.aeval v p)
  refine ⟨q, n, fun {F} _ _ g hg ↦ ?_⟩
  let l : S →ₐ[qbar] F := IsLocalization.Away.liftAlgHom (y 0) (isUnit_iff_ne_zero.mpr hg)
  have hl (a : Polynomial qbar) : l (f a) = g a :=
    IsLocalization.Away.lift_eq (g := g.toRingHom) _ (isUnit_iff_ne_zero.mpr hg) a
  have hratio (i : Fin 2) : l (v i) = g (y i.succ.castSucc) / g (y 0) := by
    apply (eq_div_iff hg).mpr
    rw [← hl, ← map_mul, hv, hl]
  change MvPolynomial.aeval v p * f (y 0) ^ n = f q at hq
  simpa only [map_mul, map_pow, MvPolynomial.comp_aeval_apply, hratio, hl] using congrArg l hq.symm

/-- The specialization argument for §6 Remark 6.2 forces integral polynomial images at
the actual exponent of the estimate on rational points, including on arbitrary basic opens. -/
public theorem forced_image {c : ℝ} (hc : 0 ≤ c) {Z : Set (Fin 2 → qbar)} (hZ : Closed Z)
    (hest : ∃ A : ℝ, ∀ x, U x → x ∉ Z → (∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)) →
      projectiveHeight (coords x) ≤ c * rad (⊥ : IntermediateField ℚ qbar) (coords x) + A)
    (s : Curve) (x : Fin 4 → Polynomial ℤ) :
    let y := fun i ↦ (x i).map (Int.castRingHom qbar)
    IsNonconstantPolynomialRelation y → fourTermImageIdeal y = s.ideal →
      c * ((geometricRootCount y : ℝ) - 2) < (maxCoordinateDegree x : ℝ) → locus s.poly ⊆ Z := by
  classical
  dsimp only
  intro hy himage hslope
  let y := fun i ↦ (x i).map (Int.castRingHom qbar)
  obtain ⟨ps, rfl⟩ := hZ
  obtain ⟨A, hA⟩ := hest
  intro a ha
  by_contra haz
  obtain ⟨p, hp, hpa⟩ : ∃ p ∈ ps, MvPolynomial.eval a p ≠ 0 := by
    by_contra! h
    exact haz ⟨ha.1, h⟩
  have hpI : p ∉ s.ideal := by
    intro h
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (show p ∈ Ideal.span {s.poly} from h)
    exact hpa (by rw [map_mul, ha.2, zero_mul])
  let f := IsScalarTower.toAlgHom qbar (Polynomial qbar) (RatFunc qbar)
  have hf : Function.Injective f := RatFunc.algebraMap_injective qbar
  have hf0 : f (y 0) ≠ 0 := fun h ↦ hy.1 0 (hf (h.trans (map_zero f).symm))
  have hgeneric (b : Poly) :
      MvPolynomial.aeval (fun i : Fin 2 ↦ f (y i.succ.castSucc) / f (y 0)) b = 0 ↔ b ∈ s.ideal := by
    rw [← himage]
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).symm
  obtain ⟨q, n, hq⟩ := clear_chart y p
  have hq_ne : q ≠ 0 := by
    intro h
    have hh := hq f hf0
    rw [h, map_zero] at hh
    exact hpI ((hgeneric p).mp ((mul_eq_zero.mp hh.symm).resolve_right (pow_ne_zero _ hf0)))
  -- Exclude all rational zeros of the cleared numerator and of the chart denominator.
  let hfS := (Polynomial.finite_setOfPred_isRoot (mul_ne_zero hq_ne (hy.1 0))).preimage
    (algebraMap ℚ qbar).injective.injOn
  let S := hfS.toFinset
  let Q : Polynomial ℚ := ∏ b ∈ S, (Polynomial.X - Polynomial.C b)
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ ↦ Polynomial.X_sub_C_ne_zero b
  let e := (IsAlgClosure.equiv ℚ qbar (AlgebraicClosure ℚ)).toRingEquiv
  obtain ⟨hy', hcount⟩ := map_relation_and_count e (show IsNonconstantPolynomialRelation y from hy)
  have hmap : (fun i ↦ (y i).map e.toRingHom) =
      fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ)) := by
    funext i
    change ((x i).map (Int.castRingHom qbar)).map e.toRingHom = _
    rw [Polynomial.map_map]
    congr 1
    ext b
    simp
  rw [hmap] at hy' hcount
  obtain ⟨r, u, z, hr, hu, hz, hval, hlarge⟩ := Arithmetic.exists_thin_specialization
    x hy' hc (by rw [hcount]; exact hslope) Q hQ (Real.exp A)
  let t := algebraMap ℚ qbar r
  have havoid : (q * y 0).eval t ≠ 0 := by
    intro h
    have hm : r ∈ S := hfS.mem_toFinset.mpr h
    apply hr
    change Polynomial.evalRingHom r Q = 0
    rw [map_prod]
    exact Finset.prod_eq_zero hm (by simp)
  rw [Polynomial.eval_mul] at havoid
  have ht0 : (y 0).eval t ≠ 0 := right_ne_zero_of_mul havoid
  have hz_ne (i : Fin 4) : z i ≠ 0 := hz.1 i (Finset.mem_univ i)
  have hzQ (i : Fin 4) : (z i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hz_ne i)
  let v (i : Fin 4) : ℚ := (z 0 : ℚ)⁻¹ * z i
  let w (i : Fin 2) := algebraMap ℚ qbar (v i.succ.castSucc)
  have hev (i : Fin 4) : (y i).eval t = algebraMap ℚ qbar (u * (z i : ℚ)) := by
    have hcomp : (algebraMap ℚ qbar).comp (Int.castRingHom ℚ) = Int.castRingHom qbar := by
      ext b
      simp
    change ((x i).map (Int.castRingHom qbar)).eval (algebraMap ℚ qbar r) = _
    rw [← hcomp, ← Polynomial.map_map, Polynomial.eval_map_apply, hval]
  have hw : w = fun i : Fin 2 ↦ (y i.succ.castSucc).eval t / (y 0).eval t := by
    funext i
    rw [hev, hev, ← map_div₀, mul_div_mul_left _ _ hu, div_eq_inv_mul]
  have hv0 : v 0 = 1 := inv_mul_cancel₀ (hzQ 0)
  have hvsum : v 0 + v 1 + v 2 + v 3 = 0 := by
    have hsum := hz.2.1
    rw [Fin.sum_univ_four] at hsum
    have hsumQ : (z 0 : ℚ) + z 1 + z 2 + z 3 = 0 := by exact_mod_cast hsum
    simp only [v, ← mul_add, hsumQ, mul_zero]
  have hlast : -1 - v 1 - v 2 = v 3 := by linear_combination hv0 - hvsum
  have hcoords (i : Fin 4) : coords w i = algebraMap ℚ qbar (v i) := by
    fin_cases i
    · change 1 = algebraMap ℚ qbar (v 0)
      rw [hv0, map_one]
    · rfl
    · rfl
    · change -1 - algebraMap ℚ qbar (v 1) - algebraMap ℚ qbar (v 2) = algebraMap ℚ qbar (v 3)
      simpa only [map_sub, map_neg, map_one] using congrArg (algebraMap ℚ qbar) hlast
  have hU : U w := by
    intro i
    rw [hcoords]
    simpa only [map_zero] using
      (algebraMap ℚ qbar).injective.ne (mul_ne_zero (inv_ne_zero (hzQ 0)) (hzQ i))
  have hspecial (b : Poly) (q' : Polynomial qbar) (n' : ℕ)
      (hb : ∀ {F : Type} [Field F] [Algebra qbar F] (g : Polynomial qbar →ₐ[qbar] F),
        g (y 0) ≠ 0 → g q' = MvPolynomial.aeval
          (fun i : Fin 2 ↦ g (y i.succ.castSucc) / g (y 0)) b * g (y 0) ^ n') :
      q'.eval t = MvPolynomial.eval w b * (y 0).eval t ^ n' := by
    have h := hb (Polynomial.aeval t) (by simpa using ht0)
    simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      ← hw, MvPolynomial.aeval_eq_eval] using h
  have hcurve : w ∈ locus s.poly := by
    obtain ⟨q', n', hq'⟩ := clear_chart y s.poly
    have hzero : q' = 0 := by
      apply hf
      rw [map_zero, hq' f hf0, (hgeneric s.poly).mpr (Ideal.subset_span (Set.mem_singleton _)),
        zero_mul]
    have h := hspecial _ _ _ hq'
    rw [hzero, Polynomial.eval_zero] at h
    exact ⟨hU, (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ ht0)⟩
  have hwZ : w ∉ {x | U x ∧ ∀ p ∈ ps, MvPolynomial.eval x p = 0} := by
    intro h
    exact (left_ne_zero_of_mul havoid) (by rw [hspecial _ _ _ hq, h.2 p hp, zero_mul])
  obtain ⟨hmem, hheight, hrad⟩ := Arithmetic.fourTerm_chart_weights z hz_ne hz.2.2 w hcoords
  have hbound := hA w hcurve.1 hwZ hmem
  rw [hheight] at hbound
  have hle := Real.le_exp_of_log_le
    (hbound.trans (add_le_add_left (mul_le_mul_of_nonneg_left hrad hc) A))
  have hR : 0 < (UniqueFactorizationMonoid.radical (∏ i, (z i).natAbs) : ℕ) :=
    Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero
  rw [Real.exp_add, mul_comm c, Real.exp_mul, Real.exp_log (by exact_mod_cast hR), mul_comm] at hle
  exact (not_le_of_gt hlarge) hle

end AbcDConjecture.Images
