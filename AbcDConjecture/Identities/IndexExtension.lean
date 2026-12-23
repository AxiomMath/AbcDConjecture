/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Reparametrization
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Coprime.Basic

/-! # Invariance of the covering index for the proof of Lemma 5.1 -/

public section

namespace AbcDConjecture.Identities

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Extend the coefficients of a rational function along a field extension, fixing the variable. -/
@[expose] noncomputable def ratFuncCoeffMap : RatFunc k →ₐ[k] RatFunc L :=
  RatFunc.mapAlgHom (Polynomial.mapAlg k L) <|
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k L).injective)

private theorem ratFuncCoeffMap_div (p q : Polynomial k) :
    ratFuncCoeffMap (L := L)
        (algebraMap (Polynomial k) (RatFunc k) p / algebraMap (Polynomial k) (RatFunc k) q) =
      algebraMap (Polynomial L) (RatFunc L) (p.map (algebraMap k L)) /
        algebraMap (Polynomial L) (RatFunc L) (q.map (algebraMap k L)) := by
  rw [ratFuncCoeffMap, RatFunc.coe_mapAlgHom_eq_coe_map, RatFunc.map_apply_div]
  simp only [Polynomial.mapAlg_eq_map]

/-- Extending coefficients sends each chart ratio to the ratio of the mapped polynomials. -/
@[simp] theorem ratFuncCoeffMap_ratio {ι : Type*} (f : ι → Polynomial k) (j i : ι) :
    ratFuncCoeffMap (L := L) (PolynomialImage.ratio f j i) =
      PolynomialImage.ratio (fun l ↦ (f l).map (algebraMap k L)) j i :=
  ratFuncCoeffMap_div (f i) (f j)

private theorem ratFuncCoeffMap_numDenom (w : RatFunc k) :
    (ratFuncCoeffMap (L := L) w).numDenom =
      (w.num.map (algebraMap k L), w.denom.map (algebraMap k L)) := by
  let u := ratFuncCoeffMap (L := L) w
  let p := w.num.map (algebraMap k L)
  let q := w.denom.map (algebraMap k L)
  have h : u =
      algebraMap (Polynomial L) (RatFunc L) p / algebraMap (Polynomial L) (RatFunc L) q := by
    rw [← ratFuncCoeffMap_div, RatFunc.num_div_denom]
  have hq : q.Monic := w.monic_denom.map _
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hq.ne_zero).mpr h
  have hcop : IsCoprime q p :=
    w.isCoprime_num_denom.symm.map (Polynomial.mapRingHom (algebraMap k L))
  have hqd : q ∣ u.denom := hcop.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left q u.num)
  have hdq : u.denom ∣ q := h ▸ RatFunc.denom_div_dvd p q
  have hd : u.denom = q :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hq u.monic_denom hqd
      (u.monic_denom.natDegree_le_of_dvd hq.ne_zero hdq)
  have hn : u.num = p := mul_right_cancel₀ hq.ne_zero (by simpa only [hd] using hcross)
  exact Prod.ext hn hd

/-- The reduced numerator commutes with extension of coefficients. -/
@[simp] theorem ratFuncCoeffMap_num (w : RatFunc k) :
    (ratFuncCoeffMap (L := L) w).num = w.num.map (algebraMap k L) :=
  congrArg Prod.fst (ratFuncCoeffMap_numDenom w)

/-- The reduced monic denominator commutes with extension of coefficients. -/
@[simp] theorem ratFuncCoeffMap_denom (w : RatFunc k) :
    (ratFuncCoeffMap (L := L) w).denom = w.denom.map (algebraMap k L) :=
  congrArg Prod.snd (ratFuncCoeffMap_numDenom w)

/-- Extending the constants of a tuple does not change the covering index of its image, as used in
the proof of Lemma 5.1. -/
theorem index_extension {k L ι : Type*} [Field k] [Field L] [Algebra k L]
    (f : ι → Polynomial k) (j : ι) :
    Module.finrank (PolynomialImage.field f j) (RatFunc k) =
      Module.finrank (PolynomialImage.field (fun i ↦ (f i).map (algebraMap k L)) j)
        (RatFunc L) := by
  let b : RatFunc k →ₐ[k] RatFunc L := ratFuncCoeffMap
  let S := Set.range (PolynomialImage.ratio f j)
  let E := PolynomialImage.field f j
  let w := RatFunc.Luroth.generator E
  have hw : E = IntermediateField.adjoin k {w} := RatFunc.Luroth.eq_adjoin_generator
  -- Mapping a generating set and then extending constants commutes with adjoining that set.
  have hadjoin (T : Set (RatFunc k)) :
      IntermediateField.adjoin L (((IntermediateField.adjoin k T).map b) : Set (RatFunc L)) =
        IntermediateField.adjoin L (b '' T) := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_adjoin_right]
  have hrange : b '' S =
      Set.range (PolynomialImage.ratio (fun i ↦ (f i).map (algebraMap k L)) j) := by
    rw [← Set.range_comp']
    exact congrArg Set.range (funext (ratFuncCoeffMap_ratio f j))
  have htarget : PolynomialImage.field (fun i ↦ (f i).map (algebraMap k L)) j =
      IntermediateField.adjoin L {b w} := by
    change IntermediateField.adjoin L
      (Set.range (PolynomialImage.ratio (fun i ↦ (f i).map (algebraMap k L)) j)) = _
    rw [← hrange, ← hadjoin S, show IntermediateField.adjoin k S = _ from hw, hadjoin,
      Set.image_singleton]
  change Module.finrank E (RatFunc k) = _
  rw [hw, htarget, RatFunc.finrank_eq_max_natDegree, RatFunc.finrank_eq_max_natDegree]
  simp only [b, ratFuncCoeffMap_num, ratFuncCoeffMap_denom,
    Polynomial.natDegree_map_eq_of_injective (algebraMap k L).injective]

end AbcDConjecture.Identities
