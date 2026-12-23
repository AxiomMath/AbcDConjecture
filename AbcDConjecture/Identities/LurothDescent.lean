/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.Definitions
public import AbcDConjecture.Remarks.Reparametrization
import AbcDConjecture.Geometry.Plane.Descent.BinaryForms
import AbcDConjecture.Geometry.Plane.Descent.Pullback
import AbcDConjecture.Identities.RootCount
import AbcDConjecture.Identities.IdentityExtension
import AbcDConjecture.Identities.PullbackValues
import AbcDConjecture.Identities.ReducedTuple
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Lüroth descent in the proof of Lemma 5.1 -/

public section

namespace AbcDConjecture.Identities

open Polynomial AbcDConjecture.Plane.Descent
open scoped IntermediateField

private theorem eq_C_mul_of_ratio {K ι : Type*} [Field K] {f : ι → Polynomial K}
    {i j : ι} {c : K} (hj : f j ≠ 0)
    (hc : PolynomialImage.ratio f j i = algebraMap K (RatFunc K) c) :
    f i = C c * f j := by
  apply RatFunc.algebraMap_injective K
  simpa only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using
    (div_eq_iff (RatFunc.algebraMap_ne_zero hj)).mp hc

private theorem imageField_ne_bot {K ι : Type*} [Field K] [Fintype ι]
    {f : ι → Polynomial K} (h : IsIdentity f) (j : ι) : PolynomialImage.field f j ≠ ⊥ := by
  intro he
  apply h.not_proportional
  refine ⟨f j, fun i ↦ ?_⟩
  have hi : PolynomialImage.ratio f j i ∈ PolynomialImage.field f j :=
    (PolynomialImage.coords f j i).property
  rw [he, IntermediateField.mem_bot] at hi
  obtain ⟨c, hc⟩ := hi
  exact ⟨c, eq_C_mul_of_ratio (h.ne_zero j) hc.symm⟩

private theorem span_binaryEval_eq_top {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι]
    {G : ι → Polynomial K} (hG : IsIdentity G) (w : RatFunc K) :
    Ideal.span (Set.range (fun i ↦ binaryEval (maxCoordinateDegree G) (G i) w.num w.denom)) =
      ⊤ := by
  classical
  let H i := binaryEval (maxCoordinateDegree G) (G i) w.num w.denom
  let I := Ideal.span (Set.range H)
  let d := Submodule.IsPrincipal.generator I
  have hI : Ideal.span {d} = I := Ideal.span_singleton_generator I
  change I = ⊤
  rw [← hI, Ideal.span_singleton_eq_top, Polynomial.isUnit_iff_degree_eq_zero]
  -- A nonunit common divisor would give a common root over the algebraic closure.
  by_contra hd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) d hd
  have hzero (i : ι) : aeval t (H i) = 0 := by
    have hi : H i ∈ I := Ideal.subset_span (Set.mem_range_self i)
    rw [← hI, Ideal.mem_span_singleton] at hi
    obtain ⟨v, hv⟩ := hi
    rw [hv, map_mul, ht, zero_mul]
  let a := aeval t w.num
  let b := aeval t w.denom
  have he (i : ι) : aeval t (H i) = binaryEval (maxCoordinateDegree G) (G i) a b :=
    map_binaryEval (aeval t) _ _ _ _
  by_cases hb : b = 0
  · have hcop : IsCoprime a b := w.isCoprime_num_denom.map (aeval t).toRingHom
    have ha : a ≠ 0 := by
      rintro ha
      obtain ⟨u, v, huv⟩ := hcop
      simp [ha, hb] at huv
    obtain ⟨i, hi⟩ := exists_degree_eq_max G
    have hn : algebraMap K (AlgebraicClosure K) ((G i).coeff (maxCoordinateDegree G)) ≠ 0 :=
      (_root_.map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr (by
        rw [← hi, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (hG.ne_zero i))
    have hi' := hzero i
    rw [he, hb, binaryEval_infty] at hi'
    exact mul_ne_zero hn (pow_ne_zero _ ha) hi'
  · obtain ⟨i, hi⟩ := (hG.extension (L := AlgebraicClosure K)).1.2.2.1 (a / b)
    have hz := hzero i
    rw [he, binaryEval_finite (degree_le_max G i) _ hb] at hz
    apply hi
    rw [Polynomial.eval_map]
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)

/-- The Lüroth criterion in the proof of Lemma 5.1: an admissible tuple admits a higher-degree
substitution exactly when its function field has covering index greater than one. -/
theorem imprimitive_iff_lt_index {K ι : Type*} [Field K] [Fintype ι]
    {f : ι → Polynomial K} (h : IsIdentity f) (j : ι) :
    IsImprimitive f ↔ 1 < Module.finrank (PolynomialImage.field f j) (RatFunc K) := by
  classical
  let : Nonempty ι := ⟨j⟩
  let P := algebraMap (Polynomial K) (RatFunc K)
  let E := PolynomialImage.field f j
  have hE : E ≠ ⊥ := imageField_ne_bot h j
  let w := RatFunc.Luroth.generator E
  have hw : ¬ ∃ c, w = RatFunc.C c := by
    rintro ⟨c, hc⟩
    exact RatFunc.Luroth.generator_spec hE
      ⟨c, by simpa only [RatFunc.algebraMap_eq_C] using hc.symm⟩
  have he : Module.finrank E (RatFunc K) = binaryDegree K w := by
    rw [show E = K⟮w⟯ from RatFunc.Luroth.eq_adjoin_generator,
      RatFunc.finrank_eq_max_natDegree, binaryDegree]
  have hpos : 0 < Module.finrank E (RatFunc K) := by
    rw [he, binaryDegree]
    exact Nat.pos_of_ne_zero fun hz ↦ hw ((RatFunc.eq_C_iff w).mpr (Nat.max_eq_zero_iff.mp hz))
  have hj : P (f j) ≠ 0 := RatFunc.algebraMap_ne_zero (h.ne_zero j)
  constructor
  · rintro ⟨G, v, -, hv, c, hc, hsub⟩
    let S := K⟮v⟯
    let t : S := ⟨v, IntermediateField.subset_adjoin K _ (Set.mem_singleton v)⟩
    let s := P (C c) * P v.denom ^ maxCoordinateDegree G
    have hs : s ≠ 0 := mul_ne_zero (RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hc))
      (pow_ne_zero _ (RatFunc.algebraMap_ne_zero v.denom_ne_zero))
    have hfi (i : ι) : P (f i) = s * aeval v (G i) := by
      rw [hsub i, map_mul, binaryEval_num_denom (degree_le_max G i) v, ← mul_assoc]
    have hle : E ≤ S := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨i, rfl⟩
      change P (f i) / P (f j) ∈ S
      rw [hfi i, hfi j, mul_div_mul_left _ _ hs]
      have hm := (aeval t (G i) / aeval t (G j)).property
      change S.val (aeval t (G i) / aeval t (G j)) ∈ S at hm
      simpa only [map_div₀, ← aeval_algHom_apply, show S.val t = v from rfl] using hm)
    have hd := IntermediateField.finrank_dvd_of_le_left hle
    rw [show S = K⟮v⟯ from rfl, RatFunc.finrank_eq_max_natDegree] at hd
    exact lt_of_lt_of_le (show 1 < binaryDegree K v from hv) (Nat.le_of_dvd hpos hd)
  · intro hind
    -- Express the chart coordinates in the Lüroth parameter and clear their denominators.
    let a := RatFunc.Luroth.algEquiv hE
    let σ : RatFunc K →ₐ[K] RatFunc K := E.val.comp a.toAlgHom
    let y i := a.symm (PolynomialImage.coords f j i)
    have hσy (i : ι) : σ (y i) = PolynomialImage.ratio f j i := by
      change E.val (a (a.symm (PolynomialImage.coords f j i))) = _
      rw [a.apply_symm_apply]
      rfl
    have hσ (p : Polynomial K) : σ (P p) = aeval w p :=
      RatFunc.Luroth.algEquiv_algebraMap hE p
    have hy (i : ι) : y i ≠ 0 := by
      intro hz
      have hi := hσy i
      rw [hz, map_zero] at hi
      exact div_ne_zero (RatFunc.algebraMap_ne_zero (h.ne_zero i)) hj hi.symm
    have hyj : y j = 1 := by
      apply σ.injective
      change σ (y j) = σ 1
      rw [hσy, map_one]
      exact div_self hj
    have hsum : ∑ i, y i = 0 := by
      apply σ.injective
      change σ (∑ i, y i) = σ 0
      rw [map_sum, map_zero]
      simp_rw [hσy, PolynomialImage.ratio, div_eq_mul_inv]
      rw [← Finset.sum_mul, ← map_sum, h.sum_eq_zero, map_zero, zero_mul]
    obtain ⟨G, b, hb, hspan, hG⟩ := (reduced_tuple K ι).1 y hy
    change ∀ i, P (G i) = b * y i at hG
    have hGn (i : ι) : G i ≠ 0 := by
      intro hz
      exact mul_ne_zero hb (hy i) (by simpa [hz] using (hG i).symm)
    have hident : IsIdentity G := by
      refine ⟨hGn, ?_, hspan, ?_⟩
      · apply RatFunc.algebraMap_injective K
        rw [map_sum, map_zero]
        change ∑ i, P (G i) = 0
        simp only [hG, ← Finset.mul_sum, hsum, mul_zero]
      · rintro ⟨u, hu⟩
        obtain ⟨cj, hcj⟩ := hu j
        have hcj0 : cj ≠ 0 := by
          rintro rfl
          exact hGn j (by simpa using hcj)
        apply h.not_proportional
        refine ⟨f j, fun i ↦ ?_⟩
        obtain ⟨ci, hci⟩ := hu i
        have hi : G i = C (ci / cj) * G j := by
          rw [hci, hcj, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hcj0]
        have hi' := congrArg P hi
        rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, hG i, hG j, hyj,
          mul_one, mul_comm (algebraMap K (RatFunc K) (ci / cj)) b] at hi'
        have hconst := congrArg σ (mul_left_cancel₀ hb hi')
        rw [hσy, AlgHom.commutes] at hconst
        exact ⟨ci / cj, eq_C_mul_of_ratio (h.ne_zero j) hconst⟩
    let H i := binaryEval (maxCoordinateDegree G) (G i) w.num w.denom
    let s := P w.denom ^ maxCoordinateDegree G * σ b / P (f j)
    have hs : s ≠ 0 := div_ne_zero (mul_ne_zero
      (pow_ne_zero _ (RatFunc.algebraMap_ne_zero w.denom_ne_zero))
      ((_root_.map_ne_zero σ).mpr hb)) hj
    have hH (i : ι) : P (H i) = s * P (f i) := by
      have ht : aeval w (G i) = σ b * PolynomialImage.ratio f j i := by
        rw [← hσ, hG i, map_mul, hσy]
      change P (binaryEval _ _ _ _) = _
      rw [binaryEval_num_denom (degree_le_max G i) w, ht]
      simp only [s, PolynomialImage.ratio, div_eq_mul_inv]
      ac_rfl
    -- Both tuples generate the unit ideal, so the rational scale is a constant.
    obtain ⟨c, hc, hcs⟩ := (reduced_tuple K ι).2 H f s
      (span_binaryEval_eq_top hident w) h.span_eq_top hs hH
    refine ⟨G, w, hident, by rw [← he]; exact hind, c⁻¹, inv_ne_zero hc, fun i ↦ ?_⟩
    apply RatFunc.algebraMap_injective K
    change P (f i) = P (C c⁻¹ * H i)
    rw [map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, map_inv₀, ← hcs, hH,
      inv_mul_cancel_left₀ hs]

end AbcDConjecture.Identities
