/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Basic.Nontrivial.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Order.KrullDimension
import Mathlib.Topology.Sober

/-!
# Geometry of the samples over the algebraic closure

A geometric threshold sample uses the base-changed scheme, its inverse boundary, and the
pulled-back reference sheaf. The log-general-type hypothesis is the `Pair` hypothesis over the
ground field.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Comparison

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}

/-- The algebraic-closure base change of a positive-dimensional projective pair has the
geometry needed to apply the numerical theorem over an algebraically closed field. The framed
reference bundle represents the pullback of the given ample sheaf. -/
public theorem geometric_sample_data [GeometricallyIntegral π] (hπ : Projective π)
    {D : Set X} (hD : IsClosed D) (hne : D ≠ Set.univ) (hPair : Pair π D)
    {H : X.Modules} (hH : IsLine H) (ha : Ample H) (hdim : 0 < topologicalKrullDim X) :
    let a := Spec.algebraMap k (AlgebraicClosure k)
    let p := pullback.fst π a
    let q := pullback.snd π a
    IsIntegral (pullback π a) ∧ Projective q ∧
      0 < topologicalKrullDim ↥(pullback π a : Scheme) ∧
      IsClosed (p ⁻¹' D) ∧ p ⁻¹' D ≠ Set.univ ∧ GeneralType q (p ⁻¹' D) ∧
      ∃ A : Line (pullback π a), Represents A ((Scheme.Modules.pullback p).obj H) ∧ A.IsAmple := by
  intro a p q
  have : IsIntegral (pullback π a) := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProjective π := (projective_iff π).mp hπ
  have : IsProjective q := inferInstanceAs (IsProjective (pullback.snd π a))
  have : Surjective a := ⟨Function.surjective_to_subsingleton a⟩
  have : Surjective p := inferInstanceAs (Surjective (pullback.fst π a))
  have hdim' : 0 < topologicalKrullDim ↥(pullback π a : Scheme) := by
    -- Surjectivity lifts nontriviality; a nongeneric point has proper irreducible closure.
    obtain ⟨x, y, hxy⟩ := Order.krullDim_pos_iff.mp hdim
    have : Nontrivial X := ⟨_, _, irreducibleSetEquivPoints.injective.ne hxy.ne⟩
    have : Nontrivial ↥(pullback π a : Scheme) := p.surjective.nontrivial
    obtain ⟨z, hz⟩ := exists_ne (genericPoint ↥(pullback π a : Scheme))
    refine Order.krullDim_pos_iff.mpr ⟨irreducibleSetEquivPoints.symm z,
      irreducibleSetEquivPoints.symm (genericPoint _),
      lt_of_le_of_ne ?_ (irreducibleSetEquivPoints.symm.injective.ne hz)⟩
    change (↑(irreducibleSetEquivPoints.symm z) : Set ↥(pullback π a : Scheme)) ⊆
      ↑(irreducibleSetEquivPoints.symm (genericPoint ↥(pullback π a : Scheme)))
    simp only [coe_irreducibleEquivPoints_symm_apply, genericPoint_closure]
    exact Set.subset_univ _
  have hne' : p ⁻¹' D ≠ Set.univ := fun e ↦
    hne (p.surjective.preimage_injective (e.trans Set.preimage_univ.symm))
  refine ⟨inferInstance, (projective_iff q).mpr inferInstance, hdim', hD.preimage p.continuous,
    hne', hPair, ?_⟩
  have : IsProper π := IsProjective.isProper π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsAffineHom p := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback π a).flip (inferInstanceAs (IsAffineHom (Spec.algebraMap k _)))
  obtain ⟨A, hA⟩ := isLine_iff_exists_representation.mp hH
  exact ⟨_, hA.pull p, (hA.ample_iff.mp ha).pull_affine p⟩

end AbcDConjecture.Vojta.Geometry.Numerical
