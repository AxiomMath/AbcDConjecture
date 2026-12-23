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
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.Finsupp.Single
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.Abel

/-! # Places and orders in a singly generated rational function field -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open scoped IntermediateField

namespace AbcDConjecture.Plane

open Polynomial

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private def parameterEquiv [IsAlgClosed K] {t : F}
    (ht : Nonconstant K t) (hgen : K⟮t⟯ = ⊤) : RatFunc K ≃ₐ[K] F :=
  let htrans : Transcendental K t := by
    rwa [Transcendental, ← mem_algebraicClosure_iff,
      (algebraicClosure K F).eq_bot_of_isAlgClosed_of_isAlgebraic]
  (RatFunc.algEquivOfTranscendental t htrans).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)

private theorem parameterEquiv_polynomial [IsAlgClosed K] {t : F}
    (ht : Nonconstant K t) (hgen : K⟮t⟯ = ⊤) (f : K[X]) :
    parameterEquiv ht hgen (algebraMap K[X] (RatFunc K) f) = aeval t f := by
  simp only [parameterEquiv, AlgEquiv.trans_apply, RatFunc.algEquivOfTranscendental_algebraMap,
    IntermediateField.equivOfEq_apply]
  exact (aeval_algHom_apply K⟮t⟯.val (IntermediateField.AdjoinSimple.gen K t) f).symm

private theorem eval_ne_zero {t : F} (e : RatFunc K ≃ₐ[K] F)
    (he : ∀ f : K[X], e (algebraMap K[X] (RatFunc K) f) = aeval t f)
    {f : K[X]} (hf : f ≠ 0) : aeval t f ≠ 0 :=
  he f ▸ (_root_.map_ne_zero e).2 (RatFunc.algebraMap_ne_zero hf)

private theorem parameter_fraction {t : F} (e : RatFunc K ≃ₐ[K] F)
    (he : ∀ f : K[X], e (algebraMap K[X] (RatFunc K) f) = aeval t f) (x : F) :
    x = aeval t (e.symm x).num / aeval t (e.symm x).denom := by
  conv_lhs => rw [← e.apply_symm_apply x, ← RatFunc.num_div_denom (e.symm x)]
  rw [map_div₀, he, he]

/-- The order on nonzero polynomials in the indicated chart. -/
private def polynomialOrder (p : Option K) (f : K[X]) : ℤ :=
  p.elim (-(f.natDegree : ℤ)) (fun a ↦ (f.rootMultiplicity a : ℤ))

private theorem polynomialOrder_C (p : Option K) (a : K) : polynomialOrder p (C a) = 0 := by
  cases p <;> simp [polynomialOrder]

private theorem polynomialOrder_mul (p : Option K) {f g : K[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polynomialOrder p (f * g) = polynomialOrder p f + polynomialOrder p g := by
  cases p <;>
    simp [polynomialOrder, natDegree_mul hf hg, rootMultiplicity_mul (mul_ne_zero hf hg), add_comm]

private theorem polynomialOrder_add (p : Option K) {f g : K[X]} (h : f + g ≠ 0) :
    min (polynomialOrder p f) (polynomialOrder p g) ≤ polynomialOrder p (f + g) := by
  cases p with
  | none =>
    simp only [polynomialOrder, Option.elim_none, min_neg_neg, neg_le_neg_iff]
    exact_mod_cast natDegree_add_le f g
  | some a =>
    simp only [polynomialOrder, Option.elim_some, ← Nat.cast_min]
    exact_mod_cast rootMultiplicity_add a h

private theorem polynomialOrder_linear [DecidableEq K] (p : Option K) (a : K) :
    polynomialOrder p (X - C a) = p.elim (-1) (fun b ↦ if a = b then 1 else 0) := by
  cases p <;> simp [polynomialOrder, rootMultiplicity_X_sub_C, eq_comm]

private def fractionOrder (p : Option K) (x : RatFunc K) : ℤ :=
  polynomialOrder p x.num - polynomialOrder p x.denom

private theorem fractionOrder_polynomial (p : Option K) (f : K[X]) :
    fractionOrder p (algebraMap K[X] (RatFunc K) f) = polynomialOrder p f := by
  simp only [fractionOrder, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, ← C_1,
    polynomialOrder_C, sub_zero]

private theorem fractionOrder_div (p : Option K) {x : RatFunc K} {f g : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hx : x = algebraMap K[X] (RatFunc K) f / algebraMap K[X] _ g) :
    fractionOrder p x = polynomialOrder p f - polynomialOrder p g := by
  have hxn : x ≠ 0 := hx ▸
    div_ne_zero (RatFunc.algebraMap_ne_zero hf) (RatFunc.algebraMap_ne_zero hg)
  have h := congrArg (polynomialOrder p) ((RatFunc.num_mul_eq_mul_denom_iff hg).2 hx)
  rw [polynomialOrder_mul p (RatFunc.num_ne_zero hxn) hg,
    polynomialOrder_mul p hf x.denom_ne_zero] at h
  dsimp [fractionOrder]
  omega

private theorem fractionOrder_mul (p : Option K) {x y : RatFunc K} (hx : x ≠ 0) (hy : y ≠ 0) :
    fractionOrder p (x * y) = fractionOrder p x + fractionOrder p y := by
  have hx' := RatFunc.num_ne_zero hx
  have hy' := RatFunc.num_ne_zero hy
  rw [fractionOrder_div p (mul_ne_zero hx' hy') (mul_ne_zero x.denom_ne_zero y.denom_ne_zero),
    polynomialOrder_mul p hx' hy', polynomialOrder_mul p x.denom_ne_zero y.denom_ne_zero]
  · dsimp [fractionOrder]
    omega
  · simp only [map_mul, mul_div_mul_comm, RatFunc.num_div_denom]

private theorem fractionOrder_add (p : Option K) {x y : RatFunc K} (hxy : x + y ≠ 0) :
    min (fractionOrder p x) (fractionOrder p y) ≤ fractionOrder p (x + y) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_add]
    exact min_le_right _ _
  by_cases hy : y = 0
  · subst y
    rw [add_zero]
    exact min_le_left _ _
  have hx' := RatFunc.num_ne_zero hx
  have hy' := RatFunc.num_ne_zero hy
  have hxg := x.denom_ne_zero
  have hyg := y.denom_ne_zero
  rw [fractionOrder_div p (x := x + y) (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero hxy)
    (mul_ne_zero hxg hyg)]
  · have h := polynomialOrder_add p (RatFunc.num_mul_denom_add_denom_mul_num_ne_zero hxy)
    rw [polynomialOrder_mul p hx' hyg, polynomialOrder_mul p hxg hy'] at h
    rw [polynomialOrder_mul p hxg hyg]
    dsimp [fractionOrder]
    omega
  · simp only [map_add, map_mul]
    rw [← div_add_div _ _ (RatFunc.algebraMap_ne_zero hxg) (RatFunc.algebraMap_ne_zero hyg)]
    simp only [RatFunc.num_div_denom]

private def parameterPlace (e : RatFunc K ≃ₐ[K] F) (p : Option K) : Place K F where
  ord x := fractionOrder p (e.symm x)
  ord_zero := by rw [map_zero, ← map_zero (algebraMap K[X] (RatFunc K)),
    fractionOrder_polynomial, ← C_0, polynomialOrder_C]
  ord_mul hx hy := by
    rw [map_mul]
    exact fractionOrder_mul p ((_root_.map_ne_zero e.symm).2 hx)
      ((_root_.map_ne_zero e.symm).2 hy)
  min_ord_le h := by
    rw [map_add]
    apply fractionOrder_add
    rw [← map_add]
    exact (_root_.map_ne_zero e.symm).2 h
  ord_algebraMap a := by
    rw [e.symm.commutes]
    change fractionOrder p (RatFunc.C a) = 0
    rw [← RatFunc.algebraMap_C, fractionOrder_polynomial, polynomialOrder_C]
  exists_ord_one := by
    classical
    cases p with
    | none =>
      let r := algebraMap K[X] (RatFunc K) 1 / algebraMap K[X] (RatFunc K) X
      refine ⟨e r, ?_⟩
      rw [e.symm_apply_apply, fractionOrder_div none one_ne_zero X_ne_zero (rfl : r = _)]
      simp [polynomialOrder]
    | some a =>
      refine ⟨e (algebraMap K[X] (RatFunc K) (X - C a)), ?_⟩
      rw [e.symm_apply_apply, fractionOrder_polynomial, polynomialOrder_linear]
      simp

private theorem parameterPlace_polynomial {t : F} (e : RatFunc K ≃ₐ[K] F)
    (he : ∀ f : K[X], e (algebraMap K[X] (RatFunc K) f) = aeval t f) (p : Option K) (f : K[X]) :
    (parameterPlace e p).ord (aeval t f) = polynomialOrder p f := by
  rw [← he]
  exact (congrArg (fractionOrder p) (e.symm_apply_apply _)).trans (fractionOrder_polynomial p f)

private theorem value_of_shift {t : F} (P : Place K F) (ht : Nonconstant K t)
    (a : K) (hreg : 0 ≤ P.ord t) (ha : 0 < P.ord (t - algebraMap K F a))
    (hu : ∀ b, 0 < P.ord (t - algebraMap K F b) → b = a) : P.value t = some a := by
  simp only [Place.value, Place.res, hreg, ite_true]
  exact congrArg some (hu _ ((Classical.epsilon_spec (p := fun b ↦
    P.Van (t - algebraMap K F b)) ⟨a, Or.inr ha⟩).resolve_left
      (sub_ne_zero.mpr fun h ↦ ht ⟨_, h.symm⟩)))

private theorem parameterPlace_value {t : F} (ht : Nonconstant K t) (e : RatFunc K ≃ₐ[K] F)
    (he : ∀ f : K[X], e (algebraMap K[X] (RatFunc K) f) = aeval t f) (p : Option K) :
    (parameterPlace e p).value t = p := by
  classical
  have hx := parameterPlace_polynomial e he p X
  rw [aeval_X] at hx
  have hl (a : K) := parameterPlace_polynomial e he p (X - C a)
  simp only [map_sub, aeval_X, aeval_C, polynomialOrder_linear] at hl
  cases p with
  | none => simp [Place.value, hx, polynomialOrder]
  | some a =>
    have hr : 0 ≤ (parameterPlace e (some a)).ord t := by simp [hx, polynomialOrder]
    refine value_of_shift _ ht a hr (by simp [hl]) ?_
    intro b hb
    simpa [hl, apply_ite] using hb

private theorem ord_one (P : Place K F) : P.ord 1 = 0 := by
  simpa only [map_one] using P.ord_algebraMap 1

private theorem ord_neg (P : Place K F) (x : F) : P.ord (-x) = P.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← neg_one_mul, P.ord_mul (neg_ne_zero.mpr one_ne_zero) hx]
  have h : P.ord (-1) = 0 := by simpa only [map_neg, map_one] using P.ord_algebraMap (-1)
  rw [h, zero_add]

private theorem ord_div (P : Place K F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x / y) = P.ord x - P.ord y := by
  have h := P.ord_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at h
  omega

/-- Agreement up to scale on linear factors determines a normalized place. -/
private theorem scale_of_linear [IsAlgClosed K] {t : F} (P : Place K F)
    (e : RatFunc K ≃ₐ[K] F) (he : ∀ f : K[X], e (algebraMap K[X] (RatFunc K) f) = aeval t f)
    (p : Option K) {n : ℤ} (hn : 0 ≤ n)
    (hl : ∀ a : K, P.ord (t - algebraMap K F a) = n * polynomialOrder p (X - C a)) :
    P = parameterPlace e p := by
  have hpoly (f : K[X]) : f ≠ 0 → P.ord (aeval t f) = n * polynomialOrder p f := by
    have hs := IsAlgClosed.splits f
    induction hs using Submonoid.closure_induction with
    | mem f hf =>
      rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · simp [polynomialOrder_C, P.ord_algebraMap]
      · simpa only [map_neg, sub_neg_eq_add, map_sub, map_add, aeval_X, aeval_C]
          using fun _ : X + C a ≠ 0 ↦ hl (-a)
    | one =>
      have hc : polynomialOrder p (1 : K[X]) = 0 := (C_1 : C (1 : K) = 1) ▸ polynomialOrder_C p 1
      simp only [map_one (aeval (R := K) t), ord_one P, hc, mul_zero, implies_true]
    | mul f g _ _ hf hg =>
      intro hfg
      obtain ⟨hf', hg'⟩ := mul_ne_zero_iff.mp hfg
      rw [map_mul, P.ord_mul (eval_ne_zero e he hf') (eval_ne_zero e he hg'),
        polynomialOrder_mul p hf' hg', hf hf', hg hg', mul_add]
  have hall (x : F) : P.ord x = n * (parameterPlace e p).ord x := by
    by_cases hx : x = 0
    · rw [hx, P.ord_zero, (parameterPlace e p).ord_zero, mul_zero]
    have hp := RatFunc.num_ne_zero ((_root_.map_ne_zero e.symm).2 hx)
    have hq := (e.symm x).denom_ne_zero
    conv_lhs => rw [parameter_fraction e he x]
    rw [ord_div P (eval_ne_zero e he hp) (eval_ne_zero e he hq), hpoly _ hp, hpoly _ hq, ← mul_sub]
    rfl
  obtain ⟨x, hx⟩ := P.exists_ord_one
  have hn' := Int.eq_one_or_neg_one_of_mul_eq_one ((hall x).symm.trans hx)
  rcases hn' with rfl | hneg
  · cases P with
    | mk ord hzero hmul hmin hmap hnorm =>
      congr
      funext x
      simpa only [one_mul, parameterPlace] using hall x
  · omega

private theorem place_eq_parameterPlace [IsAlgClosed K] {t : F} (ht : Nonconstant K t)
    (e : RatFunc K ≃ₐ[K] F) (he : ∀ f : K[X], e (algebraMap K[X] (RatFunc K) f) = aeval t f)
    (P : Place K F) : ∃ p, P = parameterPlace e p := by
  classical
  let v (a : K) := P.ord (t - algebraMap K F a)
  have hne (a : K) : t - algebraMap K F a ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ⟨a, h.symm⟩
  have hcmp (a b : K) : min (v a) 0 ≤ v b := by
    have h : (t - algebraMap K F a) + algebraMap K F (a - b) = t - algebraMap K F b := by
      rw [map_sub]
      abel
    have hu : (t - algebraMap K F a) + algebraMap K F (a - b) ≠ 0 := h.symm ▸ hne b
    simpa only [h, P.ord_algebraMap] using P.min_ord_le hu
  have hdisjoint (a b : K) (hab : a ≠ b) : min (v a) (v b) ≤ 0 := by
    have h : (t - algebraMap K F a) + -(t - algebraMap K F b) = algebraMap K F (b - a) := by
      rw [← sub_eq_add_neg, map_sub, sub_sub_sub_cancel_left]
    have hu : (t - algebraMap K F a) + -(t - algebraMap K F b) ≠ 0 := by
      rw [h]
      exact (_root_.map_ne_zero (algebraMap K F)).2 (sub_ne_zero.mpr hab.symm)
    simpa only [h, P.ord_algebraMap, ord_neg] using P.min_ord_le hu
  by_cases h : v 0 < 0
  · refine ⟨none, scale_of_linear P e he none (n := -v 0) (by omega) ?_⟩
    intro a
    have ha := hcmp 0 a
    have hb := hcmp a 0
    rw [polynomialOrder_linear, Option.elim_none, mul_neg_one, neg_neg]
    change v a = v 0
    omega
  · have hreg (a : K) : 0 ≤ v a := by have := hcmp 0 a; omega
    by_cases ha : ∃ a, 0 < v a
    · obtain ⟨a, ha⟩ := ha
      refine ⟨some a, scale_of_linear P e he _ ha.le ?_⟩
      intro b
      rw [polynomialOrder_linear, Option.elim_some]
      by_cases hb : b = a
      · subst b
        simp [v]
      · have := hdisjoint b a hb
        simp only [hb, ite_false, mul_zero]
        change v b = 0
        have := hreg b
        omega
    · have hz (a : K) : v a = 0 := by
        exact le_antisymm (not_lt.mp fun ha' ↦ ha ⟨a, ha'⟩) (hreg a)
      have hP : P = parameterPlace e none :=
        scale_of_linear P e he none (n := 0) le_rfl (by simpa [v] using hz)
      have hf : P.ord t = -1 := by
        rw [hP, ← aeval_X (R := K) t, parameterPlace_polynomial e he]
        simp [polynomialOrder]
      exact (h (by simp [v, hf])).elim

private theorem infty_space_dimension [IsAlgClosed K] {t : F} (e : RatFunc K ≃ₐ[K] F)
    (he : ∀ f : K[X], e (algebraMap K[X] (RatFunc K) f) = aeval t f)
    (hb : Function.Bijective (fun P : Place K F ↦ P.value t))
    (ho : ∀ (P : Place K F) (f : K[X]), f ≠ 0 →
      P.ord (aeval t f) = polynomialOrder (P.value t) f)
    (O : Place K F) (hO : O.value t = none) (n : ℤ) :
    ell (Finsupp.single O n) = (n + 1).toNat := by
  classical
  let N := (n + 1).toNat
  let D := Finsupp.single O n
  have hdegree (f : K[X]) (hf : f ≠ 0) : f ∈ degreeLT K N ↔ (f.natDegree : ℤ) ≤ n := by
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hf]
    dsimp [N]
    omega
  -- There is no finite pole exactly when the reduced denominator is constant.
  have hp (x : F) (hx : x ≠ 0) (hm : x ∈ space D) : ∃ f : K[X], aeval t f = x := by
    let r := e.symm x
    have hnum : r.num ≠ 0 := RatFunc.num_ne_zero ((_root_.map_ne_zero e.symm).2 hx)
    have hden := r.denom_ne_zero
    have hd : r.denom = 1 := by
      by_contra hn
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r.denom (ne_of_gt (r.monic_denom.degree_pos.mpr hn))
      obtain ⟨P, hP⟩ := hb.surjective (some a)
      change P.value t = some a at hP
      have hPO : P ≠ O := fun h ↦ by simp [h, hO] at hP
      have hnum_a : ¬ r.num.IsRoot a := by
        have hac : aeval a r.denom = 0 := by simpa [IsRoot, aeval_def] using ha
        have hnc := (aeval_ne_zero_of_isCoprime r.isCoprime_num_denom a).resolve_right
          (not_not.mpr hac)
        simpa [IsRoot, aeval_def] using hnc
      change x = 0 ∨ ∀ Q, -D Q ≤ Q.ord x at hm
      have hv := (hm.resolve_left hx) P
      simp only [D, Finsupp.single_eq_of_ne hPO, neg_zero] at hv
      rw [parameter_fraction e he x, ord_div P (eval_ne_zero e he hnum) (eval_ne_zero e he hden),
        ho P _ hnum, ho P _ hden, hP] at hv
      have hpos := rootMultiplicity_pos hden |>.2 ha
      simp only [polynomialOrder, Option.elim_some, rootMultiplicity_eq_zero hnum_a] at hv
      omega
    use r.num
    have h := parameter_fraction e he x
    change x = aeval t r.num / aeval t r.denom at h
    simpa [hd] using h.symm
  have hmem (f : K[X]) : aeval t f ∈ space D ↔ f ∈ degreeLT K N := by
    change (aeval t f = 0 ∨ ∀ P, -D P ≤ P.ord (aeval t f)) ↔ _
    by_cases hf : f = 0
    · simp [hf]
    rw [or_iff_right (eval_ne_zero e he hf), hdegree f hf]
    constructor
    · intro h
      have hi := h O
      simp only [D, Finsupp.single_eq_same, ho O f hf, hO, polynomialOrder, Option.elim_none] at hi
      omega
    · intro hd P
      by_cases h : P = O
      · subst P
        simpa [D, ho O f hf, hO, polynomialOrder] using hd
      · have hval : P.value t ≠ none := fun hva ↦ h (hb.injective (hva.trans hO.symm))
        cases hv : P.value t with
        | none => exact (hval hv).elim
        | some a => simp [D, Finsupp.single_eq_of_ne h, ho P f hf, hv, polynomialOrder]
  let A := (aeval t : K[X] →ₐ[K] F).toLinearMap
  let L : degreeLT K N →ₗ[K] space D :=
    (A.comp (degreeLT K N).subtype).codRestrict (space D) (fun f ↦ (hmem f).2 f.property)
  have hL : Function.Bijective L := by
    constructor
    · intro f g h
      apply Subtype.ext
      have ha : aeval t (f : K[X]) = aeval t (g : K[X]) := congrArg Subtype.val h
      exact RatFunc.algebraMap_injective K (e.injective (by simpa only [he] using ha))
    · intro x
      obtain ⟨f, hf⟩ : ∃ f : K[X], aeval t f = x.val := by
        by_cases hx : x.val = 0
        · exact ⟨0, by simp [hx]⟩
        · exact hp x.val hx x.property
      refine ⟨⟨f, (hmem f).1 (hf.symm ▸ x.property)⟩, Subtype.ext hf⟩
  calc
    ell D = Module.finrank K (degreeLT K N) := (LinearEquiv.ofBijective L hL).finrank_eq.symm
    _ = N := by simpa using Module.finrank_eq_card_basis (degreeLT.basis K N)

private theorem ord_zpow (P : Place K F) {x : F} (hx : x ≠ 0) (d : ℤ) :
    P.ord (x ^ d) = d * P.ord x := by
  have hpow (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
    induction n with
    | zero => simp [ord_one P]
    | succ n ih =>
      rw [pow_succ, P.ord_mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]
  cases d with
  | ofNat n =>
    change P.ord (x ^ (n : ℤ)) = (n : ℤ) * P.ord x
    rw [zpow_natCast, hpow]
  | negSucc n =>
    rw [zpow_negSucc, ← one_div, ord_div P one_ne_zero (pow_ne_zero _ hx), ord_one P, zero_sub,
      hpow, Int.negSucc_eq, neg_mul]
    rfl

/-- A product of powers of linear factors moves a divisor to infinity while preserving degree. -/
private theorem shift_to_infty {t : F} (ht : Nonconstant K t)
    (hb : Function.Bijective (fun P : Place K F ↦ P.value t))
    (ho : ∀ (P : Place K F) (f : K[X]), f ≠ 0 →
      P.ord (aeval t f) = polynomialOrder (P.value t) f)
    (O : Place K F) (hO : O.value t = none) (D : Divisor K F) :
    ∃ u : F, u ≠ 0 ∧ ∀ P : Place K F, P.ord u = D P - Finsupp.single O (deg D) P := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, by simp [ord_one]⟩
  | add D E hD hE =>
    obtain ⟨u, hu, hdu⟩ := hD
    obtain ⟨v, hv, hev⟩ := hE
    refine ⟨u * v, mul_ne_zero hu hv, fun P ↦ ?_⟩
    rw [P.ord_mul hu hv, hdu, hev, Finsupp.add_apply, map_add, Finsupp.single_add_apply]
    omega
  | single Q d =>
    have hdeg : deg (Finsupp.single Q d) = d := by simp [deg, Finsupp.liftAddHom_apply]
    rw [hdeg]
    cases hv : Q.value t with
    | none =>
      obtain rfl : Q = O := hb.injective (hv.trans hO.symm)
      exact ⟨1, one_ne_zero, fun P ↦ by rw [ord_one, sub_self]⟩
    | some a =>
      have ha : t - algebraMap K F a ≠ 0 := sub_ne_zero.mpr fun h ↦ ht ⟨a, h.symm⟩
      refine ⟨(t - algebraMap K F a) ^ d, zpow_ne_zero _ ha, fun P ↦ ?_⟩
      have h := ho P (X - C a) (X_sub_C_ne_zero a)
      rw [map_sub, aeval_X, aeval_C, polynomialOrder_linear] at h
      rw [ord_zpow P ha, h]
      cases hp : P.value t with
      | none =>
        obtain rfl : P = O := hb.injective (hp.trans hO.symm)
        have hne : P ≠ Q := fun he ↦ by simp [he, hv] at hp
        simp [Finsupp.single_eq_of_ne hne]
      | some b =>
        have hne : P ≠ O := fun he ↦ by simp [he, hO] at hp
        by_cases hab : a = b
        · subst b
          obtain rfl : P = Q := hb.injective (hp.trans hv.symm)
          simp [Finsupp.single_eq_of_ne hne]
        · have hnq : P ≠ Q := fun he ↦ hab (Option.some.inj (hv.symm.trans (he ▸ hp)))
          simp [hab, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hnq]

private theorem ell_of_shift (O : Place K F) (D : Divisor K F) {u : F} (hu : u ≠ 0)
    (ho : ∀ P : Place K F, P.ord u = D P - Finsupp.single O (deg D) P) :
    ell D = ell (Finsupp.single O (deg D)) := by
  let E := Finsupp.single O (deg D)
  let l : F ≃ₗ[K] F := (Units.mk0 u hu).mulLeftLinearEquiv K F
  have hm (x : F) : x ∈ space D ↔ l x ∈ space E := by
    change (x = 0 ∨ ∀ P, -D P ≤ P.ord x) ↔ (u * x = 0 ∨ ∀ P, -E P ≤ P.ord (u * x))
    by_cases hx : x = 0
    · simp [hx]
    simp only [hx, mul_ne_zero hu hx, false_or]
    exact forall_congr' fun P ↦ by rw [P.ord_mul hu hx, ho]; dsimp [E]; omega
  have h : (space D).map l.toLinearMap = space E := by
    ext x
    rw [Submodule.mem_map_equiv, hm, l.apply_symm_apply]
  exact (l.ofSubmodules (space D) (space E) h).finrank_eq

/-- A parameter of degree one identifies places with its finite values and infinity,
including the orders of every polynomial evaluated at the parameter. -/
theorem rational_parameter {K F : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (t : F) (ht : Nonconstant K t) (hgen : K⟮t⟯ = ⊤) :
    genus K F = 0 ∧ Function.Bijective (fun P : Place K F ↦ P.value t) ∧
      ∀ (P : Place K F) (f : Polynomial K), f ≠ 0 →
        P.ord (Polynomial.aeval t f) = (P.value t).elim (-(f.natDegree : ℤ))
          (fun a ↦ (f.rootMultiplicity a : ℤ)) := by
  let e := parameterEquiv ht hgen
  have he := parameterEquiv_polynomial ht hgen
  have hp (P : Place K F) : P = parameterPlace e (P.value t) := by
    obtain ⟨p, rfl⟩ := place_eq_parameterPlace ht e he P
    rw [parameterPlace_value ht e he]
  have hb : Function.Bijective (fun P : Place K F ↦ P.value t) := by
    constructor
    · intro P Q h
      exact (hp P).trans ((congrArg (parameterPlace e) h).trans (hp Q).symm)
    · intro p
      exact ⟨parameterPlace e p, parameterPlace_value ht e he p⟩
  have ho (P : Place K F) (f : K[X]) (_ : f ≠ 0) :
      P.ord (aeval t f) = polynomialOrder (P.value t) f := by
    conv_lhs => rw [hp P]
    exact parameterPlace_polynomial e he (P.value t) f
  refine ⟨?_, hb, ho⟩
  let O := parameterPlace e none
  have hO := parameterPlace_value ht e he none
  have hD (D : Divisor K F) : ell D = (deg D + 1).toNat := by
    obtain ⟨u, hu, hv⟩ := shift_to_infty ht hb ho O hO D
    rw [ell_of_shift O D hu hv, infty_space_dimension e he hb ho O hO]
  have hz (D : Divisor K F) : (deg D + 1 - (ell D : ℤ)).toNat = 0 := by
    rw [hD D]
    omega
  simp [genus, hz]

end

end AbcDConjecture.Plane
