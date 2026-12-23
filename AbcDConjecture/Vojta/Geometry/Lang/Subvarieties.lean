/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.KrullDimension

/-! # Restricting the exceptional locus to closed subvarieties

These inclusions allow an admissible family of points avoiding the exception to be tested
on its irreducible components. A positive-dimensional geometrically integral variety with
any point outside the exceptional locus is itself a pair of log general type.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {K : Type} [Field K] {X W : Scheme.{0}}

private lemma union_mono (p : X ⟶ Spec (.of K)) (D : Set X) (k : W ⟶ X)
    [IsClosedImmersion k] :
    exceptionalUnion (k ≫ p) (k ⁻¹' D) ⊆ k ⁻¹' exceptionalUnion p D := by
  rintro w (h | ⟨Y, i, ⟨hi, hc, hd⟩, nd, bad, y, rfl⟩)
  · exact .inl h
  · exact .inr ⟨Y, i ≫ k, ⟨hi, inferInstance, hd⟩, nd, by rwa [Category.assoc], y, rfl⟩

/-- The geometric exceptional locus of a closed subvariety maps into the ambient exception. -/
public lemma exceptional_mono (p : X ⟶ Spec (.of K)) (D : Set X) (k : W ⟶ X)
    [IsClosedImmersion k] :
    exceptionalLocus (k ≫ p) (k ⁻¹' D) ⊆ k ⁻¹' exceptionalLocus p D := by
  let a := Spec.algebraMap K (AlgebraicClosure K)
  let q := pullback.fst p a
  let q' := pullback.fst (k ≫ p) a
  let π := pullback.snd p a
  let π' := pullback.snd (k ≫ p) a
  have sq : IsPullback q π p a := .of_hasPullback ..
  have sq' : IsPullback q' π' (k ≫ p) a := .of_hasPullback ..
  let l := sq.lift (q' ≫ k) π' (by rw [Category.assoc, sq'.w])
  have l₁ : l ≫ q = q' ≫ k := sq.lift_fst ..
  have l₂ : l ≫ π = π' := sq.lift_snd ..
  have sqL : IsPullback l q' q k := .of_right (by rw [l₂]; exact sq'.flip) l₁ sq.flip
  have : IsClosedImmersion l :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) sqL.flip inferInstance
  rintro _ ⟨y, hy, rfl⟩
  change (q' ≫ k) y ∈ q '' exceptionalUnion π (q ⁻¹' D)
  rw [← l₁]
  refine ⟨l y, union_mono π (q ⁻¹' D) l ?_, rfl⟩
  rw [l₂, show l ⁻¹' (q ⁻¹' D) = (l ≫ q) ⁻¹' D from rfl, l₁]
  exact hy

/-- If the geometric exception misses a point of a positive-dimensional geometrically integral
variety, the geometric variety itself cannot be a non-general-type subvariety. -/
public lemma general_of_notMem_exceptional (p : X ⟶ Spec (.of K)) [GeometricallyIntegral p]
    [Nontrivial X] (D : Set X) {x : X} (hx : x ∉ exceptionalLocus p D) :
    D ≠ Set.univ ∧ Pair p D := by
  let a := Spec.algebraMap K (AlgebraicClosure K)
  let q := pullback.fst p a
  let π := pullback.snd p a
  have sq : IsPullback q π p a := .of_hasPullback ..
  have : Surjective a := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) sq.flip ‹_›
  have := q.surjective.nontrivial
  have := GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  obtain ⟨y, rfl⟩ := q.surjective x
  have hy : y ∉ exceptionalUnion π (q ⁻¹' D) := fun h => hx ⟨y, h, rfl⟩
  have hD : q ⁻¹' D ≠ Set.univ := fun h => hy (.inl (by rw [h]; trivial))
  refine ⟨fun h => hD (by rw [h, Set.preimage_univ]), ?_⟩
  by_contra hn
  exact hy (.inr ⟨_, 𝟙 _, ⟨inferInstance, inferInstance,
    (nontrivial_iff_topologicalKrullDim_pos _).mp inferInstance⟩, hD,
    by rw [Category.id_comp]; exact hn, y, rfl⟩)

end AbcDConjecture.Vojta.Geometry.Lang
