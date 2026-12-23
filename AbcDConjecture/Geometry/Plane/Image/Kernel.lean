/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-! # Equations of pairs of rational functions -/

public section

open scoped nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial

namespace AbcDConjecture.Plane

/-- Clear denominators and remove the content before descending divisibility from the fraction
field. -/
private theorem exists_primitive_associated_map {R E : Type*} [CommRing R] [IsDomain R]
    [Field E] [Algebra R E] [IsFractionRing R E] [NormalizedGCDMonoid R]
    {m : Polynomial E} (hm : m ≠ 0) :
    ∃ p : Polynomial R, p.IsPrimitive ∧ Associated (p.map (algebraMap R E)) m := by
  let q := IsLocalization.integerNormalization R⁰ m
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec R⁰ m
  have hq' : q.map (algebraMap R E) = C (algebraMap R E b) * m := by
    simpa [q, Algebra.smul_def] using hq
  have hb' : IsUnit (C (algebraMap R E b)) :=
    (isUnit_iff_ne_zero.mpr (by simpa using
      (IsFractionRing.injective R E).ne (nonZeroDivisors.ne_zero hb))).map C
  have hc : IsUnit (C (algebraMap R E q.content)) := by
    apply IsUnit.map C
    apply isUnit_iff_ne_zero.mpr
    have hc₀ : q.content ≠ 0 :=
      content_eq_zero_iff.not.mpr (IsFractionRing.integerNormalization_eq_zero_iff.not.mpr hm)
    simpa using (IsFractionRing.injective R E).ne hc₀
  refine ⟨q.primPart, q.isPrimitive_primPart, ?_⟩
  have h : C (algebraMap R E q.content) * q.primPart.map (algebraMap R E) =
      C (algebraMap R E b) * m := by
    rw [← Polynomial.map_C, ← Polynomial.map_mul, ← q.eq_C_content_mul_primPart, hq']
  exact (associated_unit_mul_right _ _ hc).trans
    (h.symm ▸ associated_unit_mul_left _ _ hb')

private theorem ratFunc_pair_kernel_of_second {K : Type*} [Field K]
    (y : Fin 2 → RatFunc K) (hy : ¬ ∃ c, y 1 = RatFunc.C c) :
    ∃ p : MvPolynomial (Fin 2) K, Irreducible p ∧
      RingHom.ker (MvPolynomial.aeval y).toRingHom = Ideal.span {p} := by
  classical
  let R := Algebra.adjoin K {y 1}
  let E := IntermediateField.adjoin K {y 1}
  have ht := (y 1).transcendental_of_ne_C hy
  let : UniqueFactorizationMonoid R := ht.uniqueFactorizationMonoid_adjoin
  let : NormalizedGCDMonoid R := Nonempty.some inferInstance
  let e₀ : MvPolynomial (Fin 1) K ≃ₐ[K] R :=
    (MvPolynomial.uniqueAlgEquiv K (Fin 1)).trans (Polynomial.algEquivOfTranscendental K _ ht)
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Polynomial R :=
    (MvPolynomial.finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv e₀)
  let φ : Polynomial R →ₐ[K] RatFunc K :=
    ((Polynomial.aeval (R := E) (y 0)).restrictScalars K).comp
      (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K R E))
  have he : φ.comp e.toAlgHom = MvPolynomial.aeval y := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [φ, e, MvPolynomial.finSuccEquiv_X_zero]
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [MvPolynomial.aeval_X]
      change φ ((Polynomial.mapAlgEquiv e₀) ((MvPolynomial.finSuccEquiv K 1)
        (MvPolynomial.X (0 : Fin 1).succ))) = y (0 : Fin 1).succ
      rw [MvPolynomial.finSuccEquiv_X_succ]
      simp only [Fin.isValue, coe_mapAlgEquiv, AlgEquiv.toRingHom_trans, map_C, RingHom.coe_comp,
        RingHom.coe_coe, Function.comp_apply, MvPolynomial.uniqueAlgEquiv_apply,
        MvPolynomial.eval₂_X, AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom,
        IsScalarTower.coe_toAlgHom, aeval_C, IntermediateField.algebraMap_apply,
        Fin.succ_zero_eq_one, φ, e₀]
      change (↑(Polynomial.algEquivOfTranscendental K (y 1) ht Polynomial.X) : RatFunc K) = y 1
      rw [Polynomial.algEquivOfTranscendental_apply_X]
  let : Algebra.IsAlgebraic E (RatFunc K) := (y 1).isAlgebraic_adjoin_simple_X' hy
  have hInt : IsIntegral E (y 0) := (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have hm := minpoly.irreducible hInt
  obtain ⟨p, hp, hassoc⟩ := exists_primitive_associated_map (R := R) hm.ne_zero
  have hirr : Irreducible p :=
    hp.irreducible_iff_irreducible_map_fraction_map.mpr (hassoc.symm.irreducible hm)
  refine ⟨e.symm p, (MulEquiv.irreducible_iff e.symm.toMulEquiv).2 hirr, ?_⟩
  ext q
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← he]
  change Polynomial.aeval (y 0) ((e q).map (algebraMap R E)) = 0 ↔ e.symm p ∣ q
  rw [← minpoly.dvd_iff]
  rw [← hassoc.dvd_iff_dvd_left, ← hp.dvd_iff_fraction_map_dvd_fraction_map (K := E)]
  exact ⟨fun h => by simpa using map_dvd e.symm h, fun h => by simpa using map_dvd e h⟩

/-- The evaluation kernel of two rational functions, at least one nonconstant, is generated
by an irreducible bivariate polynomial. -/
theorem ratFunc_pair_kernel {K : Type*} [Field K] (y : Fin 2 → RatFunc K)
    (hy : ∃ i, ¬ ∃ c, y i = RatFunc.C c) :
    ∃ p : MvPolynomial (Fin 2) K, Irreducible p ∧
      RingHom.ker (MvPolynomial.aeval y).toRingHom = Ideal.span {p} := by
  obtain ⟨i, hi⟩ := hy
  let σ := Equiv.swap (1 : Fin 2) i
  let e := MvPolynomial.renameEquiv K σ
  have hy' : ¬ ∃ c, (y ∘ σ) 1 = RatFunc.C c := by simpa [σ] using hi
  obtain ⟨p, hp, hk⟩ := ratFunc_pair_kernel_of_second (y ∘ σ) hy'
  refine ⟨e p, (MulEquiv.irreducible_iff e.toMulEquiv).2 hp, ?_⟩
  ext q
  have heq : MvPolynomial.aeval y q = MvPolynomial.aeval (y ∘ σ) (e.symm q) := by
    rw [← MvPolynomial.aeval_rename, ← MvPolynomial.renameEquiv_apply]
    exact congrArg (MvPolynomial.aeval y) (e.apply_symm_apply q).symm
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change MvPolynomial.aeval y q = 0 ↔ _
  rw [heq]
  change (MvPolynomial.aeval (y ∘ σ)).toRingHom (e.symm q) = 0 ↔ _
  rw [← (RingHom.mem_ker (f := (MvPolynomial.aeval (y ∘ σ)).toRingHom)), hk,
    Ideal.mem_span_singleton]
  exact ⟨fun h => by simpa using map_dvd e h, fun h => by simpa using map_dvd e.symm h⟩

end AbcDConjecture.Plane
