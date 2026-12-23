/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.Place
import AbcDConjecture.Transcendence.Geo.Resolution.IdealGenerators
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.RingCriterion
import AbcDConjecture.Transcendence.Geo.Smooth.RingTangent
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Clean coordinate flags

The tangent criterion and coordinate exchange give coordinates adapted to a flag of clean ideals.
The maximal ideal is clean: a basis of its cotangent space lifts to partial coordinates.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

open AbcDConjecture AbcDConjecture.AlgebraicGeometry
open IsLocalRing (ResidueField residue)
open scoped BigOperators KaehlerDifferential TensorProduct

private lemma formalCoord_of_surjective_evalPi {R A B ι : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] {f : R →+* A} {z : ι → A}
    (hf : f.FormallySmooth) (ft : f.EssFiniteType) (x : A →+* B) [IsLocalHom x]
    (h : Function.Surjective (RingHom.Tangent.evalPi f x z)) : f.FormalCoord z := by
  algebraize [f, x]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom x›
  refine RingHom.FormalCoord.of_linearMap (R := R) (S := B) hf fun v => ?_
  obtain ⟨d, hd⟩ := h v
  obtain ⟨l, rfl⟩ := (RingHom.Tangent.cotangentEquiv R A B).surjective d
  exact ⟨l, fun i => (RingHom.Tangent.cotangentEquiv_apply l (z i)).symm.trans (congrFun hd i)⟩

variable {k : Type} [Field k] [CharZero k]
variable {P : Place k} {H C : Ideal P.A} {c d : ℕ} {ι : Type} {z : ι → P.A}

namespace Place

/-- A partial system has at most as many coordinates as the relative dimension. -/
lemma Coord.card_le (h : P.Coord z) : Nat.card ι ≤ P.dim :=
  h.formal.card_le h.fpAt.essFiniteType

/-- Extend a partial coordinate system to a chart. -/
lemma Coord.exists_chart (h : P.Coord z) :
    ∃ t : Fin (P.dim - Nat.card ι) → P.A, P.Chart (Sum.elim z t) := by
  obtain ⟨t, ht⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨t, h.fpAt, ht⟩

/-- Adjoin an element that has unit derivative along a direction vanishing on the old
coordinates modulo the maximal ideal. -/
lemma Coord.append_of_diff (h : P.Coord z) {t : P.A}
    (δ : P.Diff) (hδ : ∀ i, δ (z i) ∈ P.m) (u : IsUnit (δ t)) :
    P.Coord (Sum.elim z (fun _ : Unit => t)) := by
  apply coord_iff.mpr
  refine formalCoord_of_surjective_evalPi P.formallySmooth P.eft (residue P.A) fun f => ?_
  let d : P.scalar.Tangent (residue P.A) := RingHom.Tangent.map (residue P.A) δ
  have hz (i) : d (z i) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr (hδ i)
  have ht : d t ≠ 0 := (u.map (residue P.A)).ne_zero
  obtain ⟨e, he⟩ := (coord_iff.mp h).surjective_evalPi (residue P.A) (f ∘ Sum.inl)
  refine ⟨e + ((f (.inr ()) - e t) / d t) • d, funext ?_⟩
  rintro (i | ⟨⟩)
  · simp only [RingHom.Tangent.evalPi_apply, RingHom.Tangent.add_apply,
      RingHom.Tangent.smul_apply, Sum.elim_inl, hz, mul_zero, add_zero]
    exact congrFun he i
  · simp [div_mul_cancel₀ _ ht]

end Place

/-- The codimension of a proper clean ideal is at most the dimension of the place. -/
lemma Clean.le_dim (h : Clean H c) (ne : H ≠ ⊤) : c ≤ P.dim := by
  obtain ⟨z, hz, _⟩ := h ne
  simpa only [Nat.card_fin] using hz.card_le

/-- A transverse element cuts a clean ideal in codimension one more. -/
lemma Clean.section_of_diff (h : Clean H c) {t : P.A}
    (δ : P.Diff) (hδ : Logs δ H) (u : IsUnit (δ t)) :
    Clean (H ⊔ Ideal.span {t}) (c + 1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  simpa only [gen_elim, Set.range_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using
    (hz.append_of_diff δ (fun i => IsLocalRing.le_maximalIdeal he
      (hδ (Ideal.subset_span (Set.mem_range_self i)))) u).clean

/-- A generating family of the specified codimension of a proper clean ideal is a partial
coordinate system. -/
lemma Clean.coord [Finite ι] (h : Clean H c) (ne : H ≠ ⊤)
    (eq : Ideal.span (Set.range z) = H) (card : Nat.card ι = c) : P.Coord z := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨w, hw, rfl⟩ := h ne
  have hz (i : ι) : residue P.A (z i) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr
      (IsLocalRing.le_maximalIdeal ne (eq.le (Ideal.subset_span (Set.mem_range_self i))))
  have hw' (i : Fin c) : w i ∈ Ideal.span (Set.range z) :=
    eq.ge (Ideal.subset_span (Set.mem_range_self i))
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun P.A).mp (hw' i)
  -- Evaluating the old generators at a residue-field tangent vector factors through the new ones.
  let L : (ι → ResidueField P.A) →ₗ[ResidueField P.A] (Fin c → ResidueField P.A) :=
    LinearMap.pi fun i => ∑ j, residue P.A (a i j) • LinearMap.proj j
  have hL (δ : P.scalar.Tangent (residue P.A)) :
      L (RingHom.Tangent.evalPi P.scalar (residue P.A) z δ) =
        RingHom.Tangent.evalPi P.scalar (residue P.A) w δ := by
    funext i
    have hd := congrArg δ (ha i)
    simpa [L, smul_eq_mul, map_sum, RingHom.Tangent.leibniz, hz] using hd
  have hs := (Place.coord_iff.mp hw).surjective_evalPi (residue P.A)
  have hsurj : Function.Surjective L := fun y => by
    obtain ⟨δ, hδ⟩ := hs y
    exact ⟨_, (hL δ).trans hδ⟩
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun,
        ← Nat.card_eq_fintype_card, card])).mpr hsurj
  refine Place.coord_iff.mpr (formalCoord_of_surjective_evalPi P.formallySmooth P.eft
    (residue P.A) fun y => ?_)
  obtain ⟨δ, hδ⟩ := hs (L y)
  exact ⟨δ, hinj ((hL δ).trans hδ)⟩

/-- Extend a partial coordinate system within a proper clean ideal to one generating it. -/
lemma Clean.extend [Finite ι] (h : Clean C c) (ne : C ≠ ⊤)
    (hz : P.Coord z) (le : Ideal.span (Set.range z) ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (w : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ Ideal.span (Set.range z) ⊔ Ideal.span (Set.range w) = C ∧
        P.Coord (Sum.elim z w) := by
  obtain ⟨κ, _, w, card, eq⟩ := h.extend_gen ne hz le
  exact ⟨κ, inferInstance, w, card, eq, h.coord ne ((gen_elim z w).trans eq) (by
    rw [Nat.card_sum, card])⟩

/-- A clean section admits a transverse derivation preserving the original ideal. -/
lemma Clean.diff_section (h : Clean H c) {t : P.A}
    (ht : Clean (H ⊔ Ideal.span {t}) (c + 1)) (ne : H ⊔ Ideal.span {t} ≠ ⊤) :
    ∃ δ : P.Diff, Logs δ H ∧ δ t = 1 := by
  obtain ⟨z, _, rfl⟩ := h (ne_top_of_le_ne_top ne le_sup_left)
  have hco : P.Coord (Sum.elim z (fun _ : Unit => t)) :=
    ht.coord ne (by rw [gen_elim, Set.range_const]) (by
      rw [Nat.card_sum, Nat.card_fin, Nat.card_unique])
  obtain ⟨δ, hd⟩ := hco.diff (Sum.elim 0 1)
  refine ⟨δ, logs_gen fun i => ?_, hd (.inr ())⟩
  rw [show δ (z i) = 0 from hd (.inl i)]
  exact Ideal.zero_mem _

/-- The maximal ideal is generated by partial coordinates. -/
lemma Place.neat_m (P : Place k) : Neat P.m := by
  let K := ResidueField P.A
  let := P.scalar.toAlgebra
  let : Algebra k K := ((residue P.A).comp P.scalar).toAlgebra
  have : IsScalarTower k P.A K := .of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType k P.A := P.eft
  have : Algebra.EssFiniteType k K :=
    P.eft.comp (RingHom.FiniteType.of_surjective _ IsLocalRing.residue_surjective).essFiniteType
  have : Algebra.FormallySmooth k P.A := P.formallySmooth
  have : Algebra.FormallySmooth k K := Algebra.FormallySmooth.of_perfectField
  let b := Module.finBasis K (IsLocalRing.CotangentSpace P.A)
  choose v hv using fun i => (LinearMap.range_eq_top.mp P.m.toCotangent_range) (b i)
  have hk : P.m = RingHom.ker (algebraMap P.A K) := IsLocalRing.ker_residue.symm
  let e := Ideal.Cotangent.equivOfEq _ _ hk
  let l := (KaehlerDifferential.kerCotangentToTensor k P.A K).comp e.toLinearMap
  let lK := l.extendScalarsOfSurjective IsLocalRing.residue_surjective
  have hl : Function.Injective lK :=
    ((Algebra.FormallySmooth.kerCotangentToTensor_injective_iff
      (R := k) IsLocalRing.residue_surjective).mpr inferInstance).comp e.injective
  let z : Fin (Module.finrank K (IsLocalRing.CotangentSpace P.A)) → P.A := fun i => v i
  have hdz (i) : lK (b i) = 1 ⊗ₜ[P.A] KaehlerDifferential.D k P.A (z i) := by
    change KaehlerDifferential.kerCotangentToTensor k P.A K (e (b i)) = _
    rw [← hv i]
    exact (congrArg (KaehlerDifferential.kerCotangentToTensor k P.A K)
      (Ideal.Cotangent.equivOfEq_toCotangent _ _ hk (v i))).trans
        (KaehlerDifferential.kerCotangentToTensor_toCotangent k P.A K
          (LinearEquiv.ofEq _ _ hk (v i)))
  have hz : P.Coord z := Place.coord_iff.mpr (RingHom.FormalCoord.of_linearIndependent
    (R := k) ‹Algebra.FormallySmooth k P.A› (by
      convert b.linearIndependent.map' lK (LinearMap.ker_eq_bot.mpr hl) using 1
      exact funext fun i => (hdz i).symm))
  have hspan : Submodule.span P.A (Set.range v) = ⊤ := by
    apply IsLocalRing.CotangentSpace.span_image_eq_top_iff.mp
    rw [← Set.range_comp, show P.m.toCotangent ∘ v = ⇑b from funext hv]
    exact b.span_eq
  have he : Ideal.span (Set.range z) = P.m := by
    change Submodule.span P.A (Set.range (Subtype.val ∘ v)) = P.m
    rw [Set.range_comp, Submodule.span_val_image_eq_iff]
    exact hspan
  rw [← he]
  exact hz.clean.neat

end AbcDConjecture.Transcendence.Resolution
