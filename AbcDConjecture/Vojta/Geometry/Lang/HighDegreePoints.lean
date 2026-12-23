/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Sober

/-! # Closed points of high degree

Noether normalization lets us lift high-degree points of affine space to any
nonempty open of a positive-dimensional irreducible variety.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry.Lang

open scoped TensorProduct

open IntermediateField Algebra.TensorProduct in
/-- Intermediate fields of an essentially finite-type field extension are finitely generated.
Use the ideal of the tensor product cutting out the intermediate field as an equalizer. -/
public lemma fg_intermediateField {F K : Type} [Field F] [Field K] [Algebra F K]
    [Algebra.EssFiniteType F K] (E : IntermediateField F K) : E.FG := by
  let d := includeLeftSubRight F K
  have := Algebra.EssFiniteType.isNoetherianRing K (K ⊗[F] K)
  obtain ⟨s, hs, he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (isNoetherian_def.mp inferInstance (Ideal.span (d '' E)))
  choose x hx dx using fun i : s => hs i.property
  let L := adjoin F (Set.range x)
  refine fg_def.mpr ⟨_, Set.finite_range x, le_antisymm
    (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx)) fun y hy => ?_⟩
  let g := mapOfCompatibleSMul L F K K K
  have hc (z : K) : d z ∈ RingHom.ker g ↔ z ∈ L := by
    simp only [RingHom.mem_ker, d, g, includeLeftSubRight_apply, map_sub, mapOfCompatibleSMul_tmul]
    rw [← includeLeftSubRight_apply, Algebra.IsEffective.of_faithfullyFlat L K z]
    change (∃ a : L, a.val = z) ↔ _
    simp
  have hk : Ideal.span (d '' E) ≤ RingHom.ker g := by
    rw [Ideal.span, he, Submodule.span_le]
    intro i hi
    change (⟨i, hi⟩ : s).val ∈ RingHom.ker g
    rw [← dx ⟨i, hi⟩, hc]
    exact subset_adjoin F _ (Set.mem_range_self _)
  exact (hc _).mp (hk (Ideal.subset_span ⟨_, hy, rfl⟩))

open Polynomial in
private lemma not_finite (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    [FiniteDimensional ℚ K] : False := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (Module.finrank ℚ K + 2)
  have hi := cyclotomic.irreducible_rat hp'.pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K _ (degree_pos_of_irreducible hi).ne'
  have hle := minpoly.natDegree_le (A := ℚ) x
  rw [← minpoly.eq_of_irreducible_of_monic hi hx (cyclotomic.monic ..),
    natDegree_cyclotomic, Nat.totient_prime hp'] at hle
  omega

private lemma not_closed (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    [Algebra.EssFiniteType ℚ K] : False := by
  let E := algebraicClosure ℚ K
  let _ : Algebra ℚ E := E.algebra'
  have : Algebra.EssFiniteType ℚ E := IntermediateField.essFiniteType_iff.mpr
    (fg_intermediateField E)
  have : Algebra.IsAlgebraic ℚ E := algebraicClosure.isAlgebraic ℚ K
  have : Module.Finite ℚ E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : IsAlgClosed E := (algebraicClosure.isAlgClosure ℚ K).isAlgClosed
  exact not_finite E

variable (k : Type) [Field k]

private lemma high_field [CharZero k] [Algebra.EssFiniteType ℤ k] (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : FiniteDimensional k K),
      n ≤ Module.finrank k K := by
  let Ω := AlgebraicClosure k
  have h : ¬ FiniteDimensional k Ω := by
    intro hfin
    have := Algebra.EssFiniteType.of_comp ℤ ℚ k
    have := Algebra.EssFiniteType.comp ℚ k Ω
    exact not_closed Ω
  obtain ⟨K, hK, hdeg⟩ := IntermediateField.exists_lt_finrank_of_infinite_dimensional h n
  exact ⟨K, inferInstance, inferInstance, hK, hdeg.le⟩

/-- Lift a residue field along a finite surjective morphism of affines. -/
private lemma high_lift (S R : Type) [CommRing S] [Algebra k S] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R]
    (a : S →ₐ[k] R) (ha : Function.Injective a) (hi : a.toRingHom.Finite)
    (K : Type) [Field K] [Algebra k K] (b : S →ₐ[k] K) (hb : Function.Surjective b) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (f : R →ₐ[k] L), Function.Surjective f ∧ Module.finrank k K ≤ Module.finrank k L := by
  let := a.toRingHom.toAlgebra
  have : Module.Finite S R := RingHom.finite_algebraMap.mp hi
  have := RingHom.ker_isMaximal_of_surjective b.toRingHom hb
  obtain ⟨Q, _, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := R) (RingHom.ker b.toRingHom) (by
      rw [(RingHom.injective_iff_ker_eq_bot (algebraMap S R)).mp ha]; exact bot_le)
  let := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ Q)
  let e := b.liftOfSurjective hb ((Ideal.Quotient.mkₐ k Q).comp a) (by
    intro x hx
    change (Ideal.Quotient.mk Q) (a x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h.ge hx))
  exact ⟨_, _, _, this, _, Ideal.Quotient.mkₐ_surjective k Q,
    LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) e.injective⟩

open MvPolynomial in
private lemma high_affine [CharZero k] [Algebra.EssFiniteType ℤ k]
    (R : Type) [CommRing R] [Nontrivial R]
    [Algebra k R] [Algebra.FiniteType k R] (hr : ¬ Module.Finite k R) (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (f : R →ₐ[k] L), Function.Surjective f ∧ n ≤ Module.finrank k L := by
  obtain ⟨K, _, _, _, hc⟩ := high_field k n
  obtain ⟨s, a, ha, hi⟩ := exists_finite_inj_algHom_of_fg k R
  have : Nonempty (Fin s) := by
    by_contra! he
    have : (algebraMap k (MvPolynomial (Fin s) k)).Finite :=
      RingHom.Finite.of_surjective _ (isEmptyAlgEquiv k _).symm.surjective
    apply hr
    apply RingHom.finite_algebraMap.mp
    rw [← a.comp_algebraMap]
    exact RingHom.Finite.comp hi this
  let b := Field.powerBasisOfFiniteOfSeparable k K
  have hs : Function.Surjective (aeval (R := k) fun _ : Fin s => b.gen) := by
    rw [← AlgHom.range_eq_top, aeval_range, Set.range_const]
    exact b.adjoin_gen_eq_top
  obtain ⟨L, _, _, _, f, hf, hdeg⟩ := high_lift k _ R a ha hi K _ hs
  exact ⟨L, _, _, inferInstance, f, hf, hc.trans hdeg⟩

/-- Every nonempty open of a nontrivial irreducible variety contains closed points of
arbitrarily high degree over the base field. -/
public lemma high_point {k : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℤ k]
    {X : Scheme.{0}} [IrreducibleSpace X] [Nontrivial X]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [IsSeparated c]
    (U : X.Opens) (hU : genericPoint X ∈ U) (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : FiniteDimensional k L)
      (s : Spec (.of L) ⟶ U.toScheme),
      IsClosedImmersion (s ≫ U.ι) ∧ (s ≫ U.ι) ≫ c = Spec.algebraMap k L ∧
      n ≤ Module.finrank k L := by
  obtain ⟨V, aff, hV, hle⟩ := exists_isAffineOpen_mem_and_subset hU
  have le : V ≤ U := hle
  let R : CommRingCat := Γ(X, V)
  let j : Spec R ⟶ U.toScheme := aff.isoSpec.inv ≫ X.homOfLE le
  have : IsOpenImmersion j := IsOpenImmersion.comp aff.isoSpec.inv (X.homOfLE le)
  let i := j ≫ U.ι
  have : IsOpenImmersion i := IsOpenImmersion.comp j U.ι
  let := (Spec.preimage (i ≫ c)).hom.toAlgebra
  have e : Spec.algebraMap k R = i ≫ c := Spec.map_preimage _
  have : Algebra.FiniteType k R := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff.mp
      (show LocallyOfFiniteType (Spec.algebraMap k R) from e.symm ▸ inferInstance))
  have : Nonempty V := ⟨⟨_, hV⟩⟩
  have : Nontrivial R := inferInstanceAs (Nontrivial Γ(X, V))
  -- If the affine open were finite over the base, it would be closed and dense in `X`.
  have hr : ¬ Module.Finite k R := by
    intro h
    have : IsFinite (i ≫ c) := e ▸
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr h)
    have := IsProper.of_comp i c
    have : IsDominant i := ⟨i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
    have := surjective_of_isDominant_of_isClosed_range i i.isClosedMap.isClosed_range
    have := IsLocallyArtinian.of_locallyQuasiFinite (i ≫ c)
    have (x : X) : IsClosed {x} := by
      obtain ⟨y, rfl⟩ := i.surjective x
      rw [← Set.image_singleton]
      exact i.isClosedMap _ isClosed_singleton
    have : T1Space X := ⟨this⟩
    obtain ⟨x, y, hne⟩ := exists_pair_ne X
    exact hne ((genericPoint_specializes x).eq.symm.trans (genericPoint_specializes y).eq)
  obtain ⟨L, _, _, _, f, hf, hn⟩ := high_affine k R hr n
  let s := Spec.map (CommRingCat.ofHom f.toRingHom)
  refine ⟨L, _, _, ‹_›, s ≫ j, ?_⟩
  rw [Category.assoc]
  have w : (s ≫ i) ≫ c = Spec.algebraMap k L := by
    rw [Category.assoc, ← e, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext f.comp_algebraMap
  -- Properness over the separated target makes the point closed in `X`, not just in `V`.
  have : IsFinite ((s ≫ i) ≫ c) := w.symm ▸
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr ‹_›)
  have := IsProper.of_comp (s ≫ i) c
  have : IsClosedImmersion s := .spec_of_surjective _ hf
  exact ⟨IsClosedImmersion.of_isPreimmersion (s ≫ i) (s ≫ i).isClosedMap.isClosed_range, w, hn⟩

end AbcDConjecture.Vojta.Geometry.Lang
