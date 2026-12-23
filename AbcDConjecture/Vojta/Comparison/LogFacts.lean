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
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Variety
import AbcDConjecture.Vojta.Geometry.Logarithmic.LogMeaning

/-! # Logarithmic facts for a smooth proper variety

The geometric comparison for arbitrary algebraic extensions supplies both directions of descent
for the actual normal crossings ideal. The boundary and chosen sheaf comparisons provide the
other fields of `LogFacts` for the same ideal.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Comparison

/-- All logarithmic facts in the Vojta setup, including geometric descent of crossings and
the universal characterization of the chosen log canonical sheaf. -/
public theorem logFacts {X : Scheme.{0}} {k : Type} [Field k] [CharZero k] [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [IsProper π] [Smooth π] : LogFacts π where
  snc _ := normalCrossings_of_simple
  empty := ((Geometry.logMeaning π).snc ∅).mp (Geometry.logMeaning π).empty.1 |>.2.2
  empty_log _ := empty_log π
  divisor _ := divisor_of_normalCrossings π
  geometric _ := ((Geometry.logMeaning π).geometric
    (IsPullback.of_hasPullback π (Spec.algebraMap k (AlgebraicClosure k)))).2 _
  canonical D hD := by
    have r := represents_logCanonicalBundle π hD
    refine ⟨r.line, fun L => ?_⟩
    rw [logCanonical_iff hD]
    constructor
    · rintro ⟨i⟩
      obtain ⟨j⟩ := r
      exact ⟨j ≪≫ i.symm⟩
    · rintro ⟨i⟩
      exact r.trans i

end AbcDConjecture.Vojta.Comparison
