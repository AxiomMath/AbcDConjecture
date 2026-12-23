/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Representation
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Comparison.VolumeCriterion
import AbcDConjecture.Vojta.Geometry.Comparison.VolumeGrowth
import AbcDConjecture.Vojta.Comparison.LogFacts
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Bigness of a line sheaf and the variety facts

Realization preserves the Hilbert function of a framed line: the dimensions of global sections
agree at every tensor power, and these dimensions are finite for proper schemes over a field.
-/

open AlgebraicGeometry CategoryTheory Opposite
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {k : Type} [Field k] {L : Line X} {M : X.Modules}

/-- On a proper integral variety in characteristic zero the sheaf-theoretic definition by
maximal-order growth is equivalent to geometric bigness of its framed presentation. -/
public theorem Represents.big_iff [CharZero k] [IsIntegral X] (π : X ⟶ Spec (.of k)) [IsProper π]
    (r : Represents L M) : Big π M ↔ Geometry.Big L := by
  obtain ⟨e⟩ := r
  exact (big_iso π e).trans (Geometry.big_iff_big_sheaf π L).symm

/-- Properness, not projectivity, suffices for finite dimensionality of sections of a line. -/
public theorem Represents.finite_sections [CharZero k] [IsIntegral X] (π : X ⟶ Spec (.of k))
    [IsProper π] (r : Represents L M) : letI := sectionsOver π M; Module.Finite k Γ(M, ⊤) := by
  let := sectionsOver π M
  obtain ⟨e⟩ := r
  let F : X.Modules ⥤ ModuleCat Γ(X, ⊤) :=
    Scheme.Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation _ (op ⊤)
  let G := F ⋙ ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  have : Module.Finite k (G.obj (Geometry.Bridge.sheaf L)) := (Geometry.volumeSpec π L).finite
  exact Module.Finite.of_surjective (G.mapIso e.symm).toLinearEquiv.toLinearMap
    (G.mapIso e.symm).toLinearEquiv.surjective

/-- All `VarietyFacts` for a proper integral variety in characteristic zero. -/
public theorem variety [CharZero k] [IsIntegral X] (π : X ⟶ Spec (.of k)) [IsProper π] :
    VarietyFacts π where
  dim := by
    obtain ⟨n, hn, _⟩ := (Geometry.volumeSpec π 1).growth
    exact ⟨n, hn.symm⟩
  finite M h := by
    obtain ⟨_, r⟩ := isLine_iff_exists_representation.mp h
    exact r.finite_sections π
  positivity _ _ _ e := ⟨big_iso π e, ample_iso e⟩
  log _ := logFacts π

end AbcDConjecture.Vojta.Comparison
