/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sober
import AbcDConjecture.Vojta.Geometry.Exceptional.BaseChange

/-! # Descent of the exceptional locus from the algebraic closure

The projection is integral and surjective. In particular it takes closed sets to closed
sets, and its generic fibre has a single underlying point for a geometrically integral
variety. Hence properness of the exceptional locus does not require closedness.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.Exceptional

variable {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) {D : Set X}

/-- Every boundary point lifts to a geometric boundary point. -/
public lemma boundary_subset_exceptionalLocus : D ⊆ exceptionalLocus π D := by
  let := surjective_algebraicClosure_fst π
  intro x hx
  obtain ⟨y, rfl⟩ := (pullback.fst π (Spec.algebraMap k (AlgebraicClosure k))).surjective x
  exact ⟨y, Or.inl hx, rfl⟩

end AbcDConjecture.Vojta.Geometry.Exceptional
