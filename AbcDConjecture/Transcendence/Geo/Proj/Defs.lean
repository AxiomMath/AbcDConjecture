/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.FiniteType

/-!
# Projective space as a scheme: definitions

## Main definitions

* `PSpace`: projective space over ℤ, with proper structural map for finitely many coordinates.
* `IsProjective`, `IsQuasiProjective`: projectivity and quasi-projectivity with a global
  embedding into a trivial projective space over the target.

## Main results

* `isProjective_iff`: a morphism is projective in this sense if and only if it is
  quasi-projective and proper.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace AbcDConjecture.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Absolute projective space with coordinates indexed by `ι`. -/
@[expose] def PSpace (ι : Type) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule ι ℤ)

/-- Absolute projective space is the Proj of the graded polynomial ring over ℤ. -/
theorem PSpace.eq_proj (ι : Type) :
    PSpace ι = Proj (MvPolynomial.homogeneousSubmodule ι ℤ) := by rfl

variable {X S : Scheme.{0}}

section

variable (ι : Type) [Finite ι]
variable (R : Type) [CommRing R]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R

private theorem proper_aux :
    IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
  let : IsScalarTower R (𝒜 0) (MvPolynomial ι R) :=
    IsScalarTower.of_algebraMap_eq' (R := R) (S := 𝒜 0) (A := MvPolynomial ι R) (by ext; rfl)
  let : Algebra.FiniteType (𝒜 0) (MvPolynomial ι R) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0)))) := by
    apply IsClosedImmersion.spec_of_surjective
    change Function.Surjective (algebraMap R (𝒜 0))
    rintro ⟨p, hp⟩
    rw [MvPolynomial.homogeneousSubmodule_zero] at hp
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp hp
    exact ⟨n, Subtype.ext hn⟩
  infer_instance

/-- Absolute projective space with finitely many coordinates is proper over the terminal scheme. -/
instance : IsProper (terminal.from (PSpace ι)) := by
  rw [PSpace.eq_proj]
  suffices ∀ (f : Proj (MvPolynomial.homogeneousSubmodule ι ℤ) ⟶ Spec (.of ℤ)),
      IsProper f → IsProper (terminal.from _) from this _ (proper_aux ι ℤ)
  intro f hf
  rw [Subsingleton.elim (terminal.from _) (f ≫
    (specZIsTerminal.uniqueUpToIso terminalIsTerminal).hom)]
  infer_instance

/-- Relative projective space with finitely many coordinates is proper over its base. -/
instance : IsProper (prod.fst : S ⨯ PSpace ι ⟶ S) :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasBinaryProduct' _ _).flip (by infer_instance)

end

/-- Projectivity in the strong sense, with a global projective embedding
in a *trivial* projective space of finite dimension (over the target).
This is the usual notion for affine target. -/
class IsProjective (f : X ⟶ S) : Prop where
  /-- A closed immersion into relative projective space over `S`. -/
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsClosedImmersion (prod.lift f g)

/-- Quasi-projectivity in the strong sense, using a trivial projective space
as in `IsProjective`. Includes a quasi-compactness condition. -/
class IsQuasiProjective (f : X ⟶ S) : Prop where
  /-- An immersion into relative projective space over `S`. -/
  embedding :
    ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ PSpace ι), IsImmersion (prod.lift f g)
  /-- The morphism to the base is quasi-compact. -/
  quasiCompact : QuasiCompact f

variable (f : X ⟶ S)

/-- A projective morphism is proper. -/
theorem IsProjective.isProper [IsProjective f] : IsProper f := by
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

/-- A projective morphism is quasi-projective. -/
theorem IsProjective.isQuasiProjective [IsProjective f] : IsQuasiProjective f := by
  have := IsProjective.isProper f
  obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := f)
  exact ⟨⟨ι, ‹_›, g, inferInstance⟩, inferInstance⟩

/-- A quasi-projective morphism is separated. -/
theorem IsQuasiProjective.isSeparated [IsQuasiProjective f] : IsSeparated f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

/-- A quasi-projective morphism is locally of finite type. -/
theorem IsQuasiProjective.locallyOfFiniteType [IsQuasiProjective f] : LocallyOfFiniteType f := by
  obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
  rw [← prod.lift_fst f g]
  infer_instance

/-- A morphism is projective if and only if it is quasi-projective and proper. -/
theorem isProjective_iff :
    IsProjective f ↔ IsQuasiProjective f ∧ IsProper f := by
  constructor
  · intro h
    exact ⟨IsProjective.isQuasiProjective f, IsProjective.isProper f⟩
  · rintro ⟨h, _⟩
    obtain ⟨ι, _, g, hg⟩ := IsQuasiProjective.embedding (f := f)
    have : IsProper (prod.lift f g) :=
      (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
    exact ⟨ι, ‹_›, g, ⟨⟨(prod.lift f g).isEmbedding, (prod.lift f g).isClosedMap.isClosed_range⟩⟩⟩

end AbcDConjecture.AlgebraicGeometry
