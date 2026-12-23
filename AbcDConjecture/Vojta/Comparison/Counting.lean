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
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Logic.Function.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Descent of points for truncated counting -/

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ Spec (.of k)}

/-- Descent preserves the underlying point, without any properness hypothesis. -/
public theorem supp_desc (x : AlgPt π) (P : FieldOfDefinition x) :
    P.desc.val (closedPoint P.F) = x.val (closedPoint (AlgebraicClosure k)) := by
  rw [← P.extends_eq]
  exact congrArg P.desc.val (Subsingleton.elim _ _)

end AbcDConjecture.Vojta.Comparison
