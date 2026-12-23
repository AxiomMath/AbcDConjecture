/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.FunctionField
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Stalks

/-! # Realizing rational adjunction frames as sections on the projective charts -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw atGen atGen_apply atGen_unit_ne_zero)
open AbcDConjecture.Transcendence.LineBundle (regular_on_iff)
open AbcDConjecture.Vojta.Comparison (Represents coord lift_section raw raw_coord raw_regOn)
open AbcDConjecture.Vojta.Geometry.Bridge (sheaf)

namespace AbcDConjecture.Plane.Adjunction

variable {X : Scheme.{0}} [IsIntegral X] {A : Line X} {M : X.Modules}

private theorem section_eq_of_atGen_eq (e : M ≅ sheaf A) {U : X.Opens} {s t : Γ(M, U)}
    (h : atGen X (raw e s) = atGen X (raw e t)) : s = t := by
  refine TopCat.Presheaf.section_ext ⟨M.presheaf, Scheme.Modules.isSheaf _⟩ U s t fun x hx ↦ ?_
  apply (coord e x).injective
  rw [raw_coord e s x hx, raw_coord e t x hx]
  exact ((raw_regOn e s) hx).eq_apply ((raw_regOn e t) hx) h

private theorem atGen_raw_restrict (e : M ≅ sheaf A) {U V : X.Opens} (ι : U ⟶ V)
    (hη : genericPoint X ∈ U) (s : Γ(M, V)) :
    atGen X (raw e (M.presheaf.map ι.op s)) = atGen X (raw e s) := by
  simp only [atGen_apply, ← raw_coord e _ _ hη, ← raw_coord e s _ (ι.le hη),
    M.presheaf.germ_res_apply]

private theorem atGen_raw_smul (e : M ≅ sheaf A) {U : X.Opens} (hη : genericPoint X ∈ U)
    (f : Γ(X, U)) (s : Γ(M, U)) :
    atGen X (raw e (f • s)) = X.presheaf.germ U (genericPoint X) hη f * atGen X (raw e s) := by
  simp only [atGen_apply, ← raw_coord e _ _ hη]
  exact (congrArg (coord e _) (PresheafOfModules.germ_smul (R := X.presheaf) (M := M.val)
    (genericPoint X) U hη f s)).trans ((coord e _).map_smul _ _)

/-- Pointwise regular adjunction frames give actual sections on each chart in every tensor
power. The degree-`d` transition of the rational frames becomes a degree-`b * d` equality of
sections on the overlap. For the signed hypersurface adjunction calculation, `d = n - 4`. -/
theorem powerSections_of_local_residue (hM : Represents A M) (U : Fin 4 → X.Opens)
    (hη : ∀ i, genericPoint X ∈ U i) (g : Fin 4 → X.functionField)
    (hlocal : ∀ i p, p ∈ U i → ∃ u : (Raw X)ˣ, A.RegAt p u.val ∧ atGen X u.val = g i)
    (z : ∀ i j, Γ(X, U i ⊓ U j)) (d : ℕ)
    (htrans : ∀ i j, g j = (X.presheaf.germ (U i ⊓ U j) (genericPoint X)
      (show genericPoint X ∈ U i ⊓ U j from ⟨hη i, hη j⟩) (z i j)) ^ d * g i) (b : ℕ) :
    ∃ (e : Vojta.tensorPow M b ≅ sheaf (A ^ b)) (ω : ∀ i, Γ(Vojta.tensorPow M b, U i)),
      (∀ i, atGen X (raw e (ω i)) = g i ^ b) ∧
      Function.Injective (fun r : Γ(X, U 0) ↦ r • ω 0) ∧
      ∀ i j, (Vojta.tensorPow M b).presheaf.map (Opens.infLERight (U i) (U j)).op (ω j) =
        (z i j) ^ (b * d) •
          (Vojta.tensorPow M b).presheaf.map (Opens.infLELeft (U i) (U j)).op (ω i) := by
  obtain ⟨e⟩ := hM.pow b
  have hex (i : Fin 4) : ∃ ω : Γ(Vojta.tensorPow M b, U i),
      atGen X (raw e ω) = g i ^ b := by
    have hreg (p : X) (hp : p ∈ U i) : (A ^ b).Regular p (g i ^ b) := by
      obtain ⟨u, hu, hval⟩ := hlocal i p hp
      rw [← hval]
      exact hu.regular.pow b
    obtain ⟨s, hs, hsg⟩ := regular_on_iff.mp hreg
    obtain ⟨ω, hω⟩ := lift_section e hs
    exact ⟨ω, (hω _ (hη i)).trans hsg⟩
  choose ω hω using hex
  refine ⟨e, ω, hω, ?_, ?_⟩
  · intro r s hrs
    obtain ⟨u, _, hu⟩ := hlocal 0 _ (hη 0)
    have hg : g 0 ≠ 0 := hu ▸ atGen_unit_ne_zero X u
    have he := congrArg (fun v : Γ(Vojta.tensorPow M b, U 0) ↦ atGen X (raw e v)) hrs
    change atGen X (raw e (r • ω 0)) = atGen X (raw e (s • ω 0)) at he
    rw [atGen_raw_smul e (hη 0), atGen_raw_smul e (hη 0), hω] at he
    exact germ_injective_of_isIntegral X (genericPoint X) (hη 0)
      (mul_right_cancel₀ (pow_ne_zero b hg) he)
  · intro i j
    have hij : genericPoint X ∈ U i ⊓ U j := ⟨hη i, hη j⟩
    apply section_eq_of_atGen_eq e
    rw [atGen_raw_smul e hij, atGen_raw_restrict e _ hij, atGen_raw_restrict e _ hij, hω, hω,
      map_pow, htrans i j, mul_pow, ← pow_mul, Nat.mul_comm d b]

end AbcDConjecture.Plane.Adjunction
