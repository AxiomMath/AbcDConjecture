/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Transcendence.Geo.Proj.Chart
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Equiv
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs

/-! # Polynomial coordinates on a projective chart over any coefficient ring -/

open MvPolynomial HomogeneousLocalization

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Degree-zero localization at a variable is a polynomial ring in the other variables,
with its standard ratios and coefficient map. -/
public theorem projective_chart (R : Type*) [CommRing R]
    (ι : Type*) (i : ι) :
    let A := homogeneousSubmodule ι R
    let B := Away A (X i)
    ∃ e : MvPolynomial {j : ι // j ≠ i} R ≃+* B,
      (∀ r : R, e (C r) = algebraMap (A 0) B (algebraMap R (A 0) r)) ∧
      ∀ j : {j : ι // j ≠ i}, e (X j) =
        HomogeneousLocalization.mk ⟨1, ⟨X j.val, isHomogeneous_X _ _⟩,
          ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩ := by
  classical
  intro A D
  let P := MvPolynomial ι R
  let Q := MvPolynomial {j : ι // j ≠ i} R
  let L := Localization (Submonoid.powers (X i : P))
  let frac (j : ι) : D :=
    HomogeneousLocalization.mk ⟨1, ⟨X j, isHomogeneous_X _ _⟩,
      ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩
  have val_frac (j : ι) : (frac j).val =
      IsLocalization.mk' L (X j) (⟨X i, Submonoid.mem_powers _⟩ :
        Submonoid.powers (X i : P)) := by
    dsimp only [frac]
    rw [val_mk, Localization.mk_eq_mk']
  let c : R →+* D := (algebraMap (A 0) D).comp (algebraMap R (A 0))
  let into : Q →+* D := eval₂Hom c (fun j ↦ frac j.val)
  have into_C (r : R) : into (C r) = c r := eval₂_C _ _ _
  have into_X (j : {j : ι // j ≠ i}) : into (X j) = frac j.val := eval₂_X _ _ _
  have val_into_C (r : R) : (into (C r)).val = algebraMap P L (C r) := by
    change algebraMap D L (into (C r)) = _
    rw [into_C]
    change algebraMap D L (algebraMap (A 0) D (algebraMap R (A 0) r)) = _
    rw [← IsScalarTower.algebraMap_apply (A 0) D L,
      IsScalarTower.algebraMap_apply (A 0) P L, SetLike.GradeZero.algebraMap_apply,
      SetLike.GradeZero.coe_algebraMap]
    rfl
  let coord (j : ι) : Q := if h : j = i then 1 else X ⟨j, h⟩
  let f : P →+* Q := eval₂Hom C coord
  have fC (r : R) : f (C r) = C r := eval₂_C _ _ _
  have fX (j : ι) : f (X j) = coord j := eval₂_X _ _ _
  have fi : f (X i) = 1 := by simp [fX, coord]
  have fj (j : {j : ι // j ≠ i}) : f (X j.val) = X j := by
    simp [fX, coord, j.property]
  have hf : IsUnit (f (X i)) := fi.symm ▸ isUnit_one
  have bij : Function.Bijective into := by
    constructor
    · let lift : L →+* Q := IsLocalization.Away.lift (X i) hf
      let back : D →+* Q := lift.comp (algebraMap D L)
      suffices h : back.comp into = RingHom.id Q from
        Function.LeftInverse.injective (f := into) (g := back) (RingHom.congr_fun h)
      apply MvPolynomial.ringHom_ext
      · intro r
        change lift ((into (C r)).val) = C r
        dsimp only [lift]
        rw [val_into_C, IsLocalization.Away.lift_eq, fC]
      · intro j
        change lift ((into (X j)).val) = X j
        dsimp only [lift]
        rw [into_X, val_frac, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
        change f (X j.val) = f (X i) * X j
        rw [fj, fi, one_mul]
    · intro z
      have hi : (X i : P) ∈ A 1 := isHomogeneous_X _ _
      obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective A hi z
      use f p
      symm
      apply val_injective
      rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
      have hp' : p.IsHomogeneous n := by
        rw [smul_eq_mul, mul_one] at hp
        exact (mem_homogeneousSubmodule n p).mp hp
      let g := (algebraMap D L).comp (into.comp f)
      change algebraMap P L p = g p * algebraMap P L (X i ^ n)
      rw [map_pow, mul_comm]
      apply AlgebraicGeometry.PSpace.hom_eval_scale hp'
      · intro r
        change algebraMap P L (C r) = (into (f (C r))).val
        rw [fC, val_into_C]
      · intro k
        change algebraMap P L (X k) = algebraMap P L (X i) * (into (f (X k))).val
        by_cases h : k = i
        · rw [h, fi, map_one, val_one, mul_one]
        · rw [fj ⟨k, h⟩, into_X, val_frac, mul_comm]
          exact (IsLocalization.mk'_spec _ _ _).symm
  exact ⟨RingEquiv.ofBijective into bij, into_C, into_X⟩

end AbcDConjecture.Threshold
