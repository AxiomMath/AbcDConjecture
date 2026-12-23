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
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Logic.Function.Basic
import Mathlib.RingTheory.RingHom.Flat

/-!
# Closed-point descent for the open height bound

The minimal descent of an algebraic point is a monomorphism. Its relative degree is the
ratio of absolute degrees used in the closed-point formulation of the degree cutoff.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.FieldOfDefinition

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} {x : AlgPt π}

/-- Any given minimal descent is a monomorphism, without hypotheses on the structure map. -/
public theorem mono_desc (P : FieldOfDefinition x) : Mono P.desc.val := by
  rcases P with ⟨F, _, _, y, hy, minimal⟩
  obtain rfl : F = Geometry.Point.field x := le_antisymm
    (minimal _ _ (Geometry.Point.extends_desc x))
    ((Geometry.Point.defined_iff x F).mp ⟨y, hy⟩)
  let i := Spec.map (CommRingCat.ofHom (Geometry.Point.field x).val.toRingHom)
  have : Flat i := Flat.SpecMap_iff.mpr (RingHom.Flat.of_isField (Field.toIsField _) _)
  have : Surjective i := ⟨Function.surjective_to_subsingleton i⟩
  have : Epi i := Flat.epi_of_flat_of_surjective i
  have h : y.val = (Geometry.Point.desc x).val :=
    (cancel_epi i).mp (hy.trans (Geometry.Point.extends_desc x).symm)
  change Mono y.val
  rw [h]
  infer_instance

end AbcDConjecture.Vojta.FieldOfDefinition
