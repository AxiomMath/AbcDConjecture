/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Geometry.Birational.Resolution
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterComparison
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Comparison of log resolutions

The resolution predicates use the same birational morphism. On its projective source, the
labelled boundary is SNC exactly when the morphism is smooth and the reduced boundary ideal
has the prescribed crossing equation in every stalk. This is a stalkwise *simple* crossing
criterion, not an inference of global labels from an étale-local normal crossings condition.
-/

open CategoryTheory _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry (IsProjective)

namespace AbcDConjecture.Vojta.Comparison

variable {k : Type} [Field k] {X Y : Scheme.{0}} {π : X ⟶ Spec (.of k)} {D : Set X}

/-- `Resolution π D f` is equivalent to a projective birational resolution with labelled simple
normal crossings boundary. -/
public theorem resolution_iff [PerfectField k] {f : Y ⟶ X} (hD : IsClosed D) :
    Resolution π D f ↔ Geometry.Resolves π D f := by
  constructor
  · rintro ⟨hi, hs, hp, hb, hd⟩
    have hproj := (projective_iff _).mp hp
    have := IsProjective.isProper (f ≫ π)
    have := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
    exact ⟨hi, hproj, hb, Geometry.snc_iff_smooth_isClosed_hasSimpleNormalCrossings.mpr
      ⟨hs, hD.preimage f.continuous, hd⟩⟩
  · rintro ⟨hi, hp, hb, hd⟩
    have := IsProjective.isProper (f ≫ π)
    have := QuasiCompact.compactSpace_of_compactSpace (f ≫ π)
    obtain ⟨hs, -, hsnc⟩ := Geometry.snc_iff_smooth_isClosed_hasSimpleNormalCrossings.mp hd
    exact ⟨hi, hs, (projective_iff _).mpr hp, hb, hsnc⟩

/-- The characteristic-zero resolution supplies the precise witness of `ProjectiveFacts.resolution`,
including the specified isomorphism on the smooth open off the boundary. -/
public theorem exists_resolution_projective [CharZero k] [IsIntegral X] [IsProjective π]
    (hD : IsClosed D) (hne : D ≠ Set.univ) :
    letI := IsProjective.isProper π
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Resolution π D f ∧
      IsIso (f ∣_ (π.smoothLocus ⊓ ⟨_, hD.isOpen_compl⟩)) := by
  obtain ⟨Y, f, hf, hU⟩ := Geometry.exists_resolves_projective π hD hne
  exact ⟨Y, f, (resolution_iff hD).mpr hf, hU⟩

end AbcDConjecture.Vojta.Comparison
