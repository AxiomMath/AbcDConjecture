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
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Exceptional.GeometricFacts
import AbcDConjecture.Vojta.Geometry.HeightAndFiniteness
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # The geometric exception and strong Bombieri–Lang finiteness -/

open AlgebraicGeometry
open CategoryTheory

namespace AbcDConjecture.Vojta

/-- Proper closedness is a geometric consequence of the pair facts. It does not follow
from finiteness of the rational points off the exceptional locus. -/
private theorem exceptional_proper_closed {k : Type} [Field k] [NumberField k]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) [GeometricallyIntegral π]
    (hproj : Projective π) (hpair : Pair π ∅) :
    IsClosed (exceptionalLocus π ∅) ∧ exceptionalLocus π ∅ ≠ Set.univ := by
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π := (Comparison.projective_iff π).mp hproj
  exact Comparison.exceptionalLocus_closed_ne_univ isClosed_empty Set.empty_ne_univ hpair

/-- Input E (§10): strong Bombieri–Lang, including proper closedness of the exceptional
locus in the projective general-type case over a number field. -/
public theorem strong_bombieri_lang :
    StrongBombieriLang ∧ ∀ {k : Type} [Field k] [NumberField k]
      {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) [GeometricallyIntegral π],
      Projective π → Pair π ∅ → IsClosed (exceptionalLocus π ∅) ∧
        exceptionalLocus π ∅ ≠ Set.univ := by
  exact ⟨Geometry.integralFiniteness, @exceptional_proper_closed⟩

end AbcDConjecture.Vojta
