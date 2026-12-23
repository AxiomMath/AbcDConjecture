/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.RingHom.Smooth

/-! # Local coordinates, ring definitions

The coordinates need not vanish or be global coordinates: the map to affine space
is required to be formally smooth (formally étale for a full chart).
-/

@[expose] public section
noncomputable section

open scoped KaehlerDifferential

namespace AbcDConjecture.RingHom

variable {R A : Type*} [CommRing R] [CommRing A] {ι : Type*}

/-- A (partial) smooth coordinate system for `f`. -/
def FormalCoord (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallySmooth

/-- A full étale coordinate system for `f`. -/
def FormalChart (f : R →+* A) (z : ι → A) : Prop :=
  (MvPolynomial.eval₂Hom f z).FormallyEtale

/-- Relative dimension, the rank of the module of Kähler differentials. This is intended
for formally smooth, essentially finite type maps to a local ring. -/
def rdim (f : R →+* A) : ℕ :=
  letI := f.toAlgebra
  Module.finrank A Ω[A⁄R]

end AbcDConjecture.RingHom
