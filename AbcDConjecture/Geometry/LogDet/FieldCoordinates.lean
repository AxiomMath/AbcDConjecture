/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Defs
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.FractionRing

/-! # Logarithmic differential coordinates on a function field -/

public section

namespace AbcDConjecture.LogDet

open scoped IntermediateField.algebraAdjoinAdjoin

/-- The coordinate differentials of a transcendence basis are a basis, by base change from
the polynomial algebra through a localization and then a separable field extension. -/
private theorem exists_basis_differentials {k K ι : Type*} [Field k] [CharZero k] [Field K]
    [Algebra k K] {t : ι → K} (ht : IsTranscendenceBasis k t) :
    ∃ b : Module.Basis ι K (KaehlerDifferential k K),
      ∀ i, b i = KaehlerDifferential.D k K (t i) := by
  let P := MvPolynomial ι k
  let A := Algebra.adjoin k (Set.range t)
  let F := IntermediateField.adjoin k (Set.range t)
  let e : P ≃ₐ[k] A := ht.1.aevalEquiv
  let _ : Algebra P F := ((algebraMap A F).comp e.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra P K := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have : IsScalarTower P F K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k P K := IsScalarTower.of_algebraMap_eq fun x ↦
    ((MvPolynomial.aeval t).commutes x).symm
  have : IsFractionRing P F := IsFractionRing.of_ringEquiv_left e.toRingEquiv fun _ ↦ rfl
  have : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.IsAlgebraic F K := ht.isAlgebraic_field
  have : Algebra.IsSeparable F K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.comp P F K
  refine ⟨((KaehlerDifferential.mvPolynomialBasis k ι).baseChange K).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k P K), fun i ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  exact congrArg (KaehlerDifferential.D k K) (MvPolynomial.aeval_X t i)

/-- In characteristic zero, a transcendental element has nonzero differential: it is one of the
coordinate differentials for a suitable transcendence basis. -/
private theorem mem_range_of_differential_eq_zero {k K : Type*} [Field k] [CharZero k]
    [IsAlgClosed k] [Field K] [Algebra k K] {z : K} (hz : KaehlerDifferential.D k K z = 0) :
    z ∈ Set.range (algebraMap k K) := by
  classical
  by_cases ha : IsAlgebraic k z
  · have := IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
    have he := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (IntermediateField.adjoin k {z})
    have hz' := IntermediateField.subset_adjoin k ({z} : Set K) (Set.mem_singleton z)
    rw [he] at hz'
    exact hz'
  · have hs : AlgebraicIndepOn k id ({z} : Set K) := by
      change AlgebraicIndependent k ((↑) : ({z} : Set K) → K)
      exact (algebraicIndependent_singleton_iff (⟨z, Set.mem_singleton z⟩ : ({z} : Set K))).2 ha
    obtain ⟨s, hzS, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨b, hb⟩ := exists_basis_differentials ht
    have hi := hb ⟨z, hzS (Set.mem_singleton z)⟩
    exact (b.ne_zero _ (hi.trans hz)).elim

/-- The logarithmic differentials of a transcendence basis form a basis of field differentials,
and vanishing of all the corresponding derivatives forces an element to be constant. -/
theorem field_coordinates {k K : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] {d : ℕ} (t : Fin d → K)
    (ht : IsTranscendenceBasis k t) (hne : ∀ i, t i ≠ 0) :
    ∃ b : Module.Basis (Fin d) K (KaehlerDifferential k K),
      (∀ i, b i = (t i)⁻¹ • KaehlerDifferential.D k K (t i)) ∧
      ∀ z : K, (∀ i, b.repr (KaehlerDifferential.D k K z) i = 0) →
        z ∈ Set.range (algebraMap k K) := by
  obtain ⟨b, hb⟩ := exists_basis_differentials ht
  have hu : ∀ i, IsUnit (t i)⁻¹ := fun i ↦ isUnit_iff_ne_zero.mpr (inv_ne_zero (hne i))
  let b' := b.isUnitSMul hu
  refine ⟨b', fun i ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Module.Basis.isUnitSMul_apply, hb]
  · apply mem_range_of_differential_eq_zero
    apply b'.repr.injective
    ext i
    simpa only [map_zero, Finsupp.zero_apply] using hz i

end AbcDConjecture.LogDet
