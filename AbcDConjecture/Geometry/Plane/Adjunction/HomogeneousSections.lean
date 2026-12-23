/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Adjunction.Monomials
public import AbcDConjecture.Geometry.Plane.Adjunction.Sections
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-! # Homogeneous monomials give sections in compatible projective chart frames -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat (Presheaf)

namespace AbcDConjecture.Plane.Adjunction

/-- The homogeneous monomial `X₀^(D-u-v) X₁^u X₂^v`, evaluated at a tuple. -/
def homogeneousMonomial {R : Type*} [CommSemiring R] {D : ℕ}
    (d : MonomialIndex D) (x : Fin 4 → R) : R :=
  x 0 ^ (D - ((exponents d).1 + (exponents d).2)) *
    x 1 ^ (exponents d).1 * x 2 ^ (exponents d).2

/-- Rescaling the tuple rescales a degree-`D` monomial by the `D`th power. -/
theorem homogeneousMonomial_scale {R : Type*} [CommSemiring R] {D : ℕ}
    (d : MonomialIndex D) (x : Fin 4 → R) (u : R) :
    homogeneousMonomial d (fun j ↦ u * x j) = homogeneousMonomial d x * u ^ D := by
  have hd : D - ((exponents d).1 + (exponents d).2) + (exponents d).1 + (exponents d).2 = D := by
    have := exponents_sum_le d
    omega
  simp only [homogeneousMonomial, mul_pow]
  rw [← show u ^ _ = u ^ D from congrArg (fun e : ℕ ↦ u ^ e) hd, pow_add, pow_add]
  ring

private theorem map_homogeneousMonomial {R S : Type*} [CommSemiring R] [CommSemiring S] {D : ℕ}
    (f : R →+* S) (d : MonomialIndex D) (x : Fin 4 → R) :
    f (homogeneousMonomial d x) = homogeneousMonomial d (f ∘ x) := by
  simp [homogeneousMonomial]

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- On the standard cover, compatible degree-`D` frames turn the homogeneous monomials into
independent global sections. Independence is tested using the ratios `X₁/X₀` and `X₂/X₀`. -/
theorem independent_homogeneousSections (π : X ⟶ Spec (.of k)) (M : X.Modules)
    (U : Fin 4 → X.Opens) (hU : ⊤ ≤ ⨆ i, U i) (x : ∀ i, Fin 4 → Γ(X, U i))
    (hx : x 0 0 = 1) (D : ℕ) (ω : ∀ i, Γ(M, U i))
    (hω : Function.Injective (fun r : Γ(X, U 0) ↦ r • ω 0))
    (ht : ∀ i h, ∃ u : Γ(X, U i ⊓ U h),
      (∀ j, X.presheaf.map (Opens.infLELeft (U i) (U h)).op (x i j) =
        u * X.presheaf.map (Opens.infLERight (U i) (U h)).op (x h j)) ∧
      M.presheaf.map (Opens.infLERight (U i) (U h)).op (ω h) =
        u ^ D • M.presheaf.map (Opens.infLELeft (U i) (U h)).op (ω i))
    (hind : letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫
                    X.presheaf.map (homOfLE (le_top : U 0 ≤ ⊤)).op).hom.toAlgebra
            LinearIndependent k (fun d : MonomialIndex D ↦
              x 0 1 ^ (exponents d).1 * x 0 2 ^ (exponents d).2)) :
    letI := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
    ∃ s : MonomialIndex D → Γ(M, ⊤), LinearIndependent k s := by
  let := Module.compHom Γ(M, ⊤) ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom
  let := chartModule π M (U 0)
  let f := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫
    X.presheaf.map (homOfLE (le_top : U 0 ≤ ⊤)).op).hom
  let := f.toAlgebra
  let c (d : MonomialIndex D) (i : Fin 4) := homogeneousMonomial d (x i)
  have hc (d : MonomialIndex D) : Presheaf.IsCompatible M.presheaf U (fun i ↦ c d i • ω i) := by
    apply compatible_chart_sections U M ω (c d)
    intro i h
    obtain ⟨u, hu, huv⟩ := ht i h
    refine ⟨u ^ D, huv, ?_⟩
    change (X.presheaf.map (Opens.infLELeft (U i) (U h)).op).hom (c d i) =
      (X.presheaf.map (Opens.infLERight (U i) (U h)).op).hom (c d h) * u ^ D
    simp only [c, map_homogeneousMonomial]
    have he : (X.presheaf.map (Opens.infLELeft (U i) (U h)).op).hom ∘ x i =
        fun j ↦ u * ((X.presheaf.map (Opens.infLERight (U i) (U h)).op).hom ∘ x h) j :=
      funext hu
    rw [he, homogeneousMonomial_scale]
  let g : Γ(X, U 0) →ₗ[k] Γ(M, U 0) :=
    { toFun := fun r ↦ r • ω 0
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := by
        intro b r
        change (f b * r) • ω 0 = f b • (r • ω 0)
        exact mul_smul .. }
  have hg : LinearIndependent k (fun d ↦ c d 0 • ω 0) := by
    have hh := hind.map' g (LinearMap.ker_eq_bot.mpr hω)
    simpa [c, homogeneousMonomial, hx, g, Function.comp_def] using hh
  obtain ⟨s, hs, _⟩ := independent_of_chart_sections π M U hU (fun d i ↦ c d i • ω i) hc 0 hg
  exact ⟨s, hs⟩

end AbcDConjecture.Plane.Adjunction
