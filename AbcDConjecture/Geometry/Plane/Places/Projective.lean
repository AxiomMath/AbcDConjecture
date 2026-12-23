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
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Properness of projective morphisms
EOF
-/

public section

namespace AbcDConjecture.Plane

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A closed subscheme of projective space over the base is proper over that base. -/
lemma isProper_of_vojta_projective {X Y : Scheme.{0}} {π : X ⟶ Y}
    (hπ : Vojta.Projective π) : IsProper π := by
  obtain ⟨ι, hι, g, hg⟩ := hπ
  let G := MvPolynomial.homogeneousSubmodule ι ℤ
  let P := Proj G
  let a : CommRingCat.of ℤ ⟶ CommRingCat.of (G 0) := CommRingCat.ofHom (Int.castRingHom _)
  let : Algebra.FiniteType (G 0) (MvPolynomial ι ℤ) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := a.hom)
    rw [show (algebraMap (G 0) (MvPolynomial ι ℤ)).comp a.hom =
      algebraMap ℤ (MvPolynomial ι ℤ) from Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have ha : Function.Surjective a.hom := by
    intro x
    have hx := x.property
    change (x : MvPolynomial ι ℤ) ∈ MvPolynomial.homogeneousSubmodule ι ℤ 0 at hx
    rw [MvPolynomial.homogeneousSubmodule_zero] at hx
    obtain ⟨n, hn⟩ := (Submodule.mem_one.mp hx)
    refine ⟨n, Subtype.ext ?_⟩
    change algebraMap (G 0) (MvPolynomial ι ℤ) (n : G 0) = _
    rw [map_intCast]
    simpa using hn
  let : IsClosedImmersion (Spec.map a) := IsClosedImmersion.spec_of_surjective a ha
  let q : P ⟶ Spec (.of ℤ) := Proj.toSpecZero G ≫ Spec.map a
  let : IsProper q := inferInstance
  have hq : q = specZIsTerminal.from P := specZIsTerminal.hom_ext _ _
  let : IsProper (prod.fst : Y ⨯ P ⟶ Y) := by
    have pb : IsPullback (prod.fst : Y ⨯ P ⟶ Y) prod.snd (specZIsTerminal.from Y) q := by
      rw [hq]
      exact IsPullback.of_is_product' (prodIsProd Y P) specZIsTerminal
    exact MorphismProperty.of_isPullback (P := @IsProper) pb.flip ‹IsProper q›
  change IsClosedImmersion (prod.lift π g) at hg
  have hproper : IsProper (prod.lift π g ≫ prod.fst) := inferInstance
  simpa only [prod.lift_fst] using hproper

end AbcDConjecture.Plane
