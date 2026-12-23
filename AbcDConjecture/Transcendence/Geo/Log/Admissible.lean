/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.RingForms
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
import AbcDConjecture.Transcendence.Geo.Log.Kaehler
import AbcDConjecture.Transcendence.Geo.Log.Prelog
import AbcDConjecture.Transcendence.Geo.QC.AffineModel
import AbcDConjecture.Transcendence.Geo.QC.Free
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Finiteness of one-forms of admissible families

A log family is admissible if it is strict or its sheaf of one-forms is a vector bundle.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry Filter Topology

namespace AbcDConjecture.Transcendence.LogFam

variable {S : LogSch} {A : LogFam S}

/-- Relative logarithmic one-forms are ordinary in the strict case;
otherwise, admissibility requires them to form a vector bundle. -/
def Admissible (A : LogFam S) : Prop := A.π.IsStrict ∨ A.diff.omega.VB

/-- A finite-type ring map has a finite module of ordinary relative one-forms. -/
lemma finite_rd {R B : Type} [CommRing R] [CommRing B]
    {f : R →+* B} (ft : f.FiniteType) : Module.Finite B (rd f).Omega := by
  let := f.toAlgebra
  have : Algebra.FiniteType R B := ft
  exact Module.Finite.equiv
    (Diff.ordEquiv (Prelog.trivHom (Prelog.triv B) (algebraMap R B)))

variable [LocallyOfFiniteType A.π.hom]

variable [IsLocallyNoetherian A.X]

/-- On a locally Noetherian source, the finite module of ordinary one-forms on
an affine neighborhood is finitely presented. -/
lemma omega_fpAt_of_strict (p : A.X)
    (strict : ∀ᶠ q in 𝓝 p, (A.π.log.stalk q).IsStrict) : A.diff.omega.FPAt p := by
  obtain ⟨V, U, e, hV, hU, hp, hs⟩ := exists_strict_affines p strict
  have : IsNoetherianRing Γ(A.X, U) :=
    IsLocallyNoetherian.component_noetherian (X := A.X) ⟨U, hU⟩
  have := finite_rd (A.π.hom.finiteType_appLE hV hU e)
  have := Module.finitePresentation_of_finite Γ(A.X, U) (rd (A.π.hom.appLE V U e).hom).Omega
  exact (affineModel_appCoord e hs hU hV).model.omega.fpAt hp

/-- An admissible family locally of finite type with locally Noetherian source
has finitely presented relative one-forms. -/
lemma Admissible.omega_fp (h : A.Admissible) : A.diff.omega.FP :=
  h.elim (fun hs p => omega_fpAt_of_strict p (.of_forall hs)) ModSh.VB.fp

end AbcDConjecture.Transcendence.LogFam
