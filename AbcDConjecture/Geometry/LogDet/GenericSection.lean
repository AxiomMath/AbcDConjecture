/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-! # Extending rational sections from stalks -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat.Presheaf

namespace AbcDConjecture.LogDet

variable {V : Scheme.{0}} [IsIntegral V]

/-- If every stalk injects into the generic stalk, sections on any open containing the
  generic point are determined by their generic germs. -/
theorem injective_genericGerm (N : V.Modules)
    (hinj : ∀ p : V, Function.Injective (genericOfStalk N p))
    {U : V.Opens} (hU : genericPoint V ∈ U) :
    Function.Injective (fun s : Γ(N, U) ↦ N.presheaf.germ U (genericPoint V) hU s) := by
  intro s t hst
  refine section_ext ⟨N.presheaf, N.isSheaf⟩ U s t fun p hp ↦ ?_
  apply hinj p
  exact ((N.presheaf.germ_stalkSpecializes_apply hp (genericPoint_specializes p) s).trans
    hst).trans (N.presheaf.germ_stalkSpecializes_apply hp (genericPoint_specializes p) t).symm

/-- A rational section which comes from every stalk is the generic value of a global section,
  provided all stalks inject into the generic stalk. If the rational section is nonzero, so is
  its global extension. -/
theorem globalOfStalk (N : V.Modules)
    (hinj : ∀ p : V, Function.Injective (genericOfStalk N p))
    (t : N.presheaf.stalk (genericPoint V))
    (ht : ∀ p : V, ∃ v : N.presheaf.stalk p, genericOfStalk N p v = t) :
    ∃ s : Γ(N, ⊤), genericValue N s = t ∧ (t ≠ 0 → s ≠ 0) := by
  classical
  choose v hv using ht
  choose U hp s hs using fun p ↦ N.presheaf.exists_germ_eq (v p)
  have hη (p : V) : genericPoint V ∈ U p :=
    (genericPoint_specializes p).mem_open (U p).isOpen (hp p)
  have hsη (p : V) : N.presheaf.germ (U p) (genericPoint V) (hη p) (s p) = t := by
    rw [← N.presheaf.germ_stalkSpecializes_apply (hp p) (genericPoint_specializes p), hs p]
    exact hv p
  have hcompat : IsCompatible N.presheaf U s := by
    intro p q
    apply injective_genericGerm N hinj (Opens.mem_inf.mpr ⟨hη p, hη q⟩)
    dsimp only
    rw [N.presheaf.germ_res_apply, N.presheaf.germ_res_apply, hsη, hsη]
  have hcover : (⊤ : V.Opens) ≤ ⨆ p, U p :=
    fun p _ ↦ Opens.mem_iSup.mpr ⟨p, hp p⟩
  let F : TopCat.Sheaf AddCommGrpCat V := ⟨N.presheaf, N.isSheaf⟩
  let i (p : V) : U p ⟶ (⊤ : V.Opens) := homOfLE le_top
  obtain ⟨z, hz, _⟩ := F.existsUnique_gluing' U ⊤ i hcover s hcompat
  have hval : genericValue N z = t := by
    let η := genericPoint V
    calc
      genericValue N z = N.presheaf.germ (U η) η (hη η) (N.presheaf.map (i η).op z) :=
        (N.presheaf.germ_res_apply (i η) η (hη η) z).symm
      _ = t := by rw [hz η, hsη]
  refine ⟨z, hval, fun hn hz₀ ↦ hn ?_⟩
  simpa [hz₀, genericValue] using hval.symm

end AbcDConjecture.LogDet
