/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Lang.FinitenessCriterion
public import AbcDConjecture.Vojta.Geometry.Lang.Nondensity
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.EssentialFiniteness
import AbcDConjecture.Vojta.Geometry.Lang.HighDegreePoints
import Mathlib.Algebra.Algebra.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.SetTheory.Cardinal.Basic

/-! # The transcendence-degree induction for Lang finiteness

In successor transcendence degree, taking the relative algebraic closure of a field generated
by all but one of the coordinates gives the field of constants for the curve step.
-/

open Cardinal

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {k K : Type} [Field k] [Field K] [Algebra k K]

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma coordinates {n : ℕ} (h : (n : Cardinal) ≤ Algebra.trdeg k K) :
    ∃ E : IntermediateField k K, Algebra.trdeg k E = n := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  have le : Cardinal.mk (Fin n) ≤ Cardinal.mk s := by rwa [hs.cardinalMk_eq_trdeg, mk_fin]
  obtain ⟨i⟩ := le
  let x : Fin n → K := Subtype.val ∘ i
  have hx : AlgebraicIndependent k x := hs.1.comp i i.injective
  refine ⟨IntermediateField.adjoin k (Set.range x), ?_⟩
  rw [← trdeg_add_eq k (Algebra.adjoin k (Set.range x)),
    trdeg_eq_zero (R := Algebra.adjoin k (Set.range x)), add_zero,
    ← hx.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp

/-- In successor transcendence degree there is a relatively algebraically closed intermediate
field over which the extension has transcendence degree one. No finite generation or
characteristic assumption is needed for this choice. -/
public lemma constants {n : ℕ} (h : Algebra.trdeg k K = n + 1) :
    ∃ E : IntermediateField k K, Algebra.trdeg E K = 1 ∧
      ∀ x : K, IsAlgebraic E x → ∃ y : E, algebraMap E K y = x := by
  have le : (n : Cardinal) ≤ Algebra.trdeg k K := h.ge.trans' le_self_add
  obtain ⟨F, hF⟩ := coordinates le
  have tr : Algebra.trdeg F K = 1 := by
    rw [← add_nat_inj n, add_comm 1, ← h, add_comm, ← hF, trdeg_add_eq k F]
  have ht : Algebra.trdeg (algebraicClosure F K) K = 1 := by
    have : FaithfulSMul F (algebraicClosure F K) :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap F (algebraicClosure F K)).injective
    rw [← trdeg_add_eq F (algebraicClosure F K), trdeg_eq_zero (R := F), zero_add] at tr
    exact tr
  refine ⟨(algebraicClosure F K).restrictScalars k, ht, fun x hx => ?_⟩
  have hm : x ∈ algebraicClosure (algebraicClosure F K) K := mem_algebraicClosure_iff.mpr hx
  rw [algebraicClosure.algebraicClosure_eq_bot] at hm
  exact IntermediateField.mem_bot.mp hm

/-- An essentially finite-type extension of fields has finite transcendence degree. -/
public lemma tr_finite [Algebra.EssFiniteType k K] : Algebra.trdeg k K < aleph0 :=
  trdeg_lt_aleph0 k K

/-- When the ambient extension is essentially of finite type, the chosen constant field
is also essentially of finite type over the original base. -/
public lemma constants_finiteType [Algebra.EssFiniteType k K] {n : ℕ}
    (h : Algebra.trdeg k K = n + 1) :
    ∃ E : IntermediateField k K, Algebra.EssFiniteType k E ∧ Algebra.trdeg E K = 1 ∧
      ∀ x : K, IsAlgebraic E x → ∃ y : E, algebraMap E K y = x := by
  obtain ⟨E, tr, hc⟩ := constants h
  exact ⟨E, IntermediateField.essFiniteType_iff.mpr (fg_intermediateField E), tr, hc⟩

open _root_.AlgebraicGeometry CategoryTheory

/-- An integral projective scheme with dense rational points is geometrically integral. -/
@[expose] public def DenseRationalGeometricIntegrality : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [Algebra.EssFiniteType ℚ L]
    {X : Scheme.{0}} [IsIntegral X] (q : X ⟶ Spec (.of L)), Projective q →
    Dense {z : X | ∃ x : Spec (.of L) ⟶ X, x ≫ q = 𝟙 _ ∧ z ∈ Set.range x} →
    GeometricallyIntegral q

/-- The geometric induction step: in a regular extension of transcendence degree one,
Lang finiteness over all finite extensions of the constant field rules out a nondensity
counterexample over the function field. -/
@[expose] public def CurveSpecialization : Prop :=
  ∀ (E L : Type) [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E]
    [Field L] [CharZero L] [Algebra E L] [IsScalarTower ℚ E L] [Algebra.EssFiniteType E L],
    Algebra.trdeg E L = 1 → (∀ x : L, IsAlgebraic E x → ∃ y : E, algebraMap E L y = x) →
    (∀ (M : Type) [Field M] [Algebra E M] [FiniteDimensional E M], Finiteness M) →
    ¬ Problem L

variable [CharZero K] [Algebra.EssFiniteType ℚ K]

/-- The number-field case and the curve specialization step imply finiteness by induction
on the transcendence degree. -/
public theorem induct (nf : NumberFieldFiniteness) (geom : DenseRationalGeometricIntegrality)
    (specialize : CurveSpecialization) (n : ℕ) (h : Algebra.trdeg ℚ K = n) : Finiteness K := by
  induction n generalizing K with
  | zero =>
    have : Algebra.IsAlgebraic ℚ K := trdeg_eq_zero_iff.mp (by simpa only [Nat.cast_zero] using h)
    have : FiniteDimensional ℚ K := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have : NumberField K := {}
    exact @reduce_to_nondensity K _ (geom K) (number_field nf)
  | succ n ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨E, hfg, tr, hc⟩ := constants_finiteType h
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
    have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp ℚ E K
    refine @reduce_to_nondensity K _ (geom K) (specialize E K tr hc ?_)
    intro L _ _ _
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
    have : Algebra.EssFiniteType ℚ L := Algebra.EssFiniteType.comp ℚ E L
    apply ih
    have hE : Algebra.trdeg ℚ E = n := by
      apply (add_nat_inj 1).mp
      rw [Nat.cast_one, ← tr, trdeg_add_eq ℚ E, h, tr]
    rw [← trdeg_add_eq ℚ E, trdeg_eq_zero (R := ↥E), add_zero, hE]

/-- Apply the finite-transcendence-degree induction to any essentially finite-type
field of characteristic zero. -/
public theorem finiteness_of_numberFields (nf : NumberFieldFiniteness)
    (geom : DenseRationalGeometricIntegrality) (specialize : CurveSpecialization) :
    Finiteness K := by
  obtain ⟨n, h⟩ := Cardinal.lt_aleph0.mp (tr_finite (k := ℚ) (K := K))
  exact induct nf geom specialize n h

end AbcDConjecture.Vojta.Geometry.Lang
