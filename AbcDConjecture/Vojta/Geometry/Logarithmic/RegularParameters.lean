/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Smooth.Regular
public import AbcDConjecture.Vojta.Statements
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Normal crossings by products of parameters

In a regular local ring, the factors of a crossing equation are characterized by independent
images in the cotangent space. Simple normal crossings give normal crossings by taking the
identity étale neighborhood at each point.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta

namespace Geometry

open Module _root_.IsLocalRing AbcDConjecture.IsLocalRing

variable {R : Type} [CommRing R] [IsRegularLocalRing R]

private lemma maximalImage :
    Ideal.cotangentImage (maximalIdeal R) = ⊤ := by
  refine top_unique ?_
  intro v _
  obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  exact Ideal.mem_cotangentImage.mpr ⟨a, a.property, rfl⟩

private lemma full_parameters {ι : Type}
    (b : Basis ι (ResidueField R) (CotangentSpace R))
    (z : ι → maximalIdeal R) (h : ∀ j, b j = jet R (z j))
    (n : ℕ) (i : Fin n → ι) (hi : Function.Injective i) :
    Crossing (Ideal.span {∏ j, (z (i j)).val}) := by
  have := b.linearIndependent.finite
  have hl : LinearIndependent (ResidueField R) (fun j => jet R (z j)) := by
    rw [← funext h]
    exact b.linearIndependent
  refine ⟨ι, inferInstance, fun j => (z j).val, fun _ _ e =>
    hl.injective (congrArg (jet R) (Subtype.ext e)), ?_, ?_, n, i, hi, rfl⟩
  · refine ker_residue.symm.trans (IsRegularLocalRing.ker_eq_span (residue R)
      residue_surjective z (fun i => ker_residue.ge (z i).property) hl ?_)
    rw [ker_residue, Ideal.cotangentRank, maximalImage, finrank_top, finrank_eq_nat_card_basis b]
  · rw [IsRegularLocalRing.dim_eq, embeddingDim, finrank_eq_nat_card_basis b]

/-- A crossing equation in a regular local ring is a product of elements with linearly
independent cotangent classes. -/
lemma parameterEquation_iff (I : Ideal R) :
    Crossing I ↔
      ∃ (n : ℕ) (t : Fin n → maximalIdeal R),
        LinearIndependent (ResidueField R) (fun j => jet R (t j)) ∧
          I = Ideal.span {∏ j, (t j).val} := by
  constructor
  · rintro ⟨ι, _, z, _, hz, hd, n, i, hi, e⟩
    let t : ι → maximalIdeal R := fun j => ⟨z j, hz.ge (Ideal.subset_span ⟨j, rfl⟩)⟩
    let := Fintype.ofFinite ι
    have hl : LinearIndependent (ResidueField R) (fun j => jet R (t j)) := by
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · rw [← Ideal.cotangentImage_span_range t]
        change ⊤ ≤ Ideal.cotangentImage (Ideal.span (Set.range z))
        rw [← hz, maximalImage]
      · rw [IsRegularLocalRing.dim_eq, embeddingDim, Nat.card_eq_fintype_card] at hd
        exact_mod_cast hd.symm
    exact ⟨n, t ∘ i, hl.comp i hi, e⟩
  · rintro ⟨n, t, h, rfl⟩
    let b := Basis.sumExtend h
    choose z e using fun j => (maximalIdeal R).toCotangent_surjective (b (.inr j))
    refine full_parameters b (Sum.elim t z) ?_ n Sum.inl Sum.inl_injective
    rintro (j | j)
    · unfold b
      rw [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
      rfl
    · exact (e j).symm

end Geometry

open CategoryTheory AlgebraicGeometry

/-- Simple normal crossings imply normal crossings, using the identity étale map. -/
lemma HasSimpleNormalCrossings.parameterNC {X : Scheme.{0}} {I : X.IdealSheafData}
    (h : HasSimpleNormalCrossings I) : HasNormalCrossings I := by
  intro x
  refine ⟨X, 𝟙 X, inferInstance, x, rfl, ?_⟩
  rw [Scheme.IdealSheafData.comap_id]
  exact h x

end AbcDConjecture.Vojta
