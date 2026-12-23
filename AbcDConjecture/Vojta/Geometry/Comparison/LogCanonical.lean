/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.CartierLine
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import AbcDConjecture.Vojta.Comparison.Variety
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalRealization

/-!
# Identification with the chosen log canonical bundle

The canonical and Cartier factors identify a realization of the log canonical predicate with
`Vojta.logCanonicalBundle`. The local equations at scheme points suffice for a smooth integral
scheme over a perfect field, without globally labelled boundary components.
-/

public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}} {k : Type} [Field k] {π : X ⟶ Spec (.of k)} {I : X.IdealSheafData}

/-- Two sheaves satisfying the log canonical bundle predicate are isomorphic. -/
theorem logCanonical_unique [Nonempty X] {L M : X.Modules}
    (hL : Vojta.IsLogCanonicalBundle π I L) (hM : Vojta.IsLogCanonicalBundle π I M) :
    Nonempty (L ≅ M) := by
  obtain ⟨K, B, hK, hB, ⟨e⟩⟩ := hL
  obtain ⟨K', B', hK', hB', ⟨e'⟩⟩ := hM
  obtain ⟨i⟩ := Comparison.canonical_unique hK hK'
  obtain ⟨j⟩ := Comparison.lineOf_unique hB hB'
  exact ⟨e ≪≫ Comparison.tensorCongr i j ≪≫ e'.symm⟩

/-- Every witness of the log canonical bundle predicate is isomorphic to the chosen bundle. -/
theorem logCanonical_chosen [Nonempty X] {L : X.Modules} (hL : Vojta.IsLogCanonicalBundle π I L) :
    Nonempty (L ≅ Vojta.logCanonicalBundle π I) := by
  apply logCanonical_unique (π := π) (I := I) hL
  exact Classical.epsilon_spec ⟨L, hL⟩

end AbcDConjecture.Vojta.Geometry
