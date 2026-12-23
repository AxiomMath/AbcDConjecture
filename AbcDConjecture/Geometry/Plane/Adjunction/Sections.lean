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
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # Gluing independent pluricanonical sections in chart frames -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat (Presheaf)

namespace AbcDConjecture.Plane.Adjunction

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- Scalar action on chart sections by restriction of the pullback of base-field functions. -/
noncomputable abbrev chartModule (π : X ⟶ Spec (.of k)) (M : X.Modules)
    (U : X.Opens) : Module k Γ(M, U) :=
  Module.compHom Γ(M, U)
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

private noncomputable def chartRestriction (π : X ⟶ Spec (.of k)) (M : X.Modules) (U : X.Opens) :
    letI := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    letI := chartModule π M U
    Γ(M, ⊤) →ₗ[k] Γ(M, U) := by
  let := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  let := chartModule π M U
  let ι : U ⟶ (⊤ : X.Opens) := homOfLE le_top
  exact { (M.presheaf.map ι.op).hom with
    map_smul' := fun a s ↦ M.map_smul ι (((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop) a) s }

/-- The local sections `cᵢ ωᵢ` agree when the coefficients and frames compensate for one another
on each overlap. -/
theorem compatible_chart_sections {I : Type*} (U : I → X.Opens) (M : X.Modules)
    (ω : ∀ i, Γ(M, U i)) (c : ∀ i, Γ(X, U i))
    (h : ∀ i j, ∃ u : Γ(X, U i ⊓ U j),
      M.presheaf.map (Opens.infLERight (U i) (U j)).op (ω j) =
        u • M.presheaf.map (Opens.infLELeft (U i) (U j)).op (ω i) ∧
      X.presheaf.map (Opens.infLELeft (U i) (U j)).op (c i) =
        X.presheaf.map (Opens.infLERight (U i) (U j)).op (c j) * u) :
    Presheaf.IsCompatible M.presheaf U (fun i ↦ c i • ω i) := by
  intro i j
  obtain ⟨u, hω, hc⟩ := h i j
  rw [M.map_smul, M.map_smul, hω, hc, mul_smul]

/-- Independent chart representatives of a compatible family give independent global sections
of the actual module sheaf. -/
theorem independent_of_chart_sections {I J : Type*}
    (π : X ⟶ Spec (.of k)) (M : X.Modules) (U : I → X.Opens) (hU : ⊤ ≤ ⨆ i, U i)
    (s : J → ∀ i : I, Γ(M, U i)) (hs : ∀ j, Presheaf.IsCompatible M.presheaf U (s j))
    (i : I) (hi : letI := chartModule π M (U i); LinearIndependent k (fun j ↦ s j i)) :
    letI := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    ∃ t : J → Γ(M, ⊤), LinearIndependent k t ∧
      ∀ j l, M.presheaf.map (homOfLE (le_top : U l ≤ ⊤)).op (t j) = s j l := by
  classical
  let := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  let := chartModule π M (U i)
  let Sh : TopCat.Sheaf _ X := ⟨M.presheaf, Scheme.Modules.isSheaf _⟩
  choose t ht using fun j ↦ (Sh.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top)
    hU (s j) (hs j)).exists
  refine ⟨t, LinearIndependent.of_comp (chartRestriction π M (U i)) ?_, ht⟩
  have eq : (chartRestriction π M (U i)) ∘ t = fun j ↦ s j i := funext fun j ↦ ht j i
  simpa only [eq] using hi

end AbcDConjecture.Plane.Adjunction
