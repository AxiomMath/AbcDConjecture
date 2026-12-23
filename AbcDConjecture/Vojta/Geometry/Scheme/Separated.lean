/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Uniqueness of extensions to separated schemes
-/

public section

open CategoryTheory AlgebraicGeometry

namespace AbcDConjecture.Vojta.Geometry

universe u

variable {X Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]

/-- A separated scheme morphism with separated target has separated source. -/
lemma sep_of_sep (f : X ⟶ Y) [IsSeparated f] [Y.IsSeparated] : X.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from f]
  infer_instance

/-- An injective ring map induces a dominant map on spectra. -/
lemma dominant_SpecMap (f : A →+* B) (hf : Function.Injective f) :
    IsDominant (Spec.map (CommRingCat.ofHom f)) := by
  constructor
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

/-- A point over a reduced ring of a separated scheme is determined after injective
extension of the ring of values. -/
lemma pt_unique [X.IsSeparated] [_root_.IsReduced A] {x y : Spec (.of A) ⟶ X}
    (f : A →+* B) (hf : Function.Injective f)
    (h : Spec.map (CommRingCat.ofHom f) ≫ x = Spec.map (CommRingCat.ofHom f) ≫ y) : x = y := by
  have := dominant_SpecMap f hf
  exact ext_of_isDominant (Spec.map (CommRingCat.ofHom f)) h

end AbcDConjecture.Vojta.Geometry
