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
public import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Topology.Sheaves.Stalks

/-! # Global sections in stalk coordinates

A choice of bases of the stalks converts global sections into tuples of scalars. This is an
injective linear map over the base field, not merely a pointwise choice of representatives.
Consequently linear relations, the dimension of a span, and proportionality at the generic
point can all be read in the chosen coordinates.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {L : X.Modules} {k : Type} [Field k]

/-- The ground-field action on sections, as in `Vojta.dimensionOfSections`. -/
public noncomputable abbrev sectionsOver (π : X ⟶ Spec (.of k)) (L : X.Modules) :=
  Module.compHom Γ(L, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom

/-- The action on a single coordinate is induced by taking the germ of a constant section. -/
public noncomputable abbrev stalkOver (π : X ⟶ Spec (.of k)) (x : X) :=
  Module.compHom (X.presheaf.stalk x) (((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop) ≫
    X.presheaf.germ ⊤ x trivial).hom

/-- The raw scalar tuple associated to a global section in arbitrary stalk coordinates. -/
@[expose] public noncomputable def sectionToRaw (π : X ⟶ Spec (.of k)) (b : StalkCoordinates L) :
    letI := sectionsOver π L
    letI := stalkOver π
    Γ(L, ⊤) →ₗ[k] ((x : X) → X.presheaf.stalk x) := by
  let := sectionsOver π L
  let := stalkOver π
  refine { toFun := fun s x => b x (L.presheaf.germ ⊤ x trivial s), map_add' := ?_,
           map_smul' := ?_ }
  · intro s t
    ext x
    simp
  · intro a s
    ext x
    change b x (L.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop) a • s)) =
      X.presheaf.germ ⊤ x trivial (((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop) a) * _
    exact (congrArg (b x) (PresheafOfModules.germ_smul (R := X.presheaf) (M := L.val)
      x ⊤ trivial (((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop) a) s)).trans ((b x).map_smul _ _)

/-- A section generates precisely when its coordinate is a unit in the local ring. -/
public theorem sectionToRaw_generates (π : X ⟶ Spec (.of k)) (b : StalkCoordinates L)
    (s : Γ(L, ⊤)) (x : X) :
    letI := sectionsOver π L
    letI := stalkOver π
    Generates L s x trivial ↔ IsUnit (sectionToRaw π b s x) := by
  change Submodule.span (X.presheaf.stalk x) {L.presheaf.germ ⊤ x trivial s} = ⊤ ↔
    IsUnit (b x (L.presheaf.germ ⊤ x trivial s))
  rw [← Submodule.map_eq_top_iff (e := b x), Submodule.map_span, Set.image_singleton]
  exact Ideal.span_singleton_eq_top

end AbcDConjecture.Vojta.Comparison
