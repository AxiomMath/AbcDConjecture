/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.CompleteLattice.Basic

/-!
# Equivalence of curve function fields

A ground-field algebra equivalence transports places, divisors, and Riemann spaces.
The degree and Riemann-space dimension of a divisor are preserved, hence so is the genus.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

universe u v w

variable {k : Type u} {F : Type v} {G : Type w} [Field k] [Field F] [Field G]
variable [Algebra k F] [Algebra k G] (e : F ≃ₐ[k] G)

/-- Pull back a place along an algebra equivalence. -/
def placeOfEquiv (P : Place k G) : Place k F where
  ord x := P.ord (e x)
  ord_zero := by simp
  ord_mul hx hy := by rw [map_mul, P.ord_mul (by simpa) (by simpa)]
  min_ord_le h := by
    rw [map_add]
    exact P.min_ord_le (by rwa [← map_add, map_ne_zero_iff _ e.injective])
  ord_algebraMap _ := by simp
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨e.symm z, by simpa⟩

/-- The equivalence of places induced contravariantly by a field equivalence. -/
def placeEquiv : Place k G ≃ Place k F where
  toFun := placeOfEquiv e
  invFun := placeOfEquiv e.symm
  left_inv P := Place.ext fun x ↦ by simp [placeOfEquiv]
  right_inv P := Place.ext fun x ↦ by simp [placeOfEquiv]

/-- The order at the pulled-back place is the original order of the image function. -/
@[simp] theorem placeEquiv_ord (P : Place k G) (x : F) :
    (placeEquiv e P).ord x = P.ord (e x) := rfl

/-- Regularity is preserved and reflected by transport of functions and places. -/
@[simp] theorem placeEquiv_reg (P : Place k G) (x : F) :
    (placeEquiv e P).Reg x ↔ P.Reg (e x) := .rfl

/-- Vanishing is preserved and reflected by transport of functions and places. -/
@[simp] theorem placeEquiv_van (P : Place k G) (x : F) :
    (placeEquiv e P).Van x ↔ P.Van (e x) := by simp [Place.Van]

/-- The ground-field residue is preserved by transport of functions and places. -/
@[simp] theorem placeEquiv_res (P : Place k G) (x : F) :
    (placeEquiv e P).res x = P.res (e x) := by simp [Place.res]

/-- Transport a divisor along a field equivalence by reindexing its coefficients. -/
def divisorEquiv : Divisor k F ≃+ Divisor k G :=
  Finsupp.domCongr (placeEquiv e).symm

variable (D : Divisor k F)

/-- The transported coefficient at a place equals the old coefficient at its pullback. -/
@[simp] theorem divisorEquiv_apply (P : Place k G) :
    divisorEquiv e D P = D (placeEquiv e P) := rfl

/-- The degree of a divisor is preserved by transport. -/
@[simp] theorem deg_divisorEquiv : deg (divisorEquiv e D) = deg D :=
  Finsupp.sum_equivMapDomain (placeEquiv e).symm D (fun _ x ↦ x)

/-- Riemann-space membership is preserved and reflected by the field equivalence. -/
@[simp] theorem mem_space_divisorEquiv (x : F) :
    e x ∈ space (divisorEquiv e D) ↔ x ∈ space D := by
  change (e x = 0 ∨ ∀ P, -D (placeEquiv e P) ≤ P.ord (e x)) ↔
    (x = 0 ∨ ∀ P, -D P ≤ P.ord x)
  rw [← (placeEquiv e).forall_congr_right]
  simp

/-- The dimensions of the corresponding Riemann spaces are equal. -/
@[simp] theorem ell_divisorEquiv : ell (divisorEquiv e D) = ell D := by
  refine (e.toLinearEquiv.ofSubmodules _ _ ?_).finrank_eq.symm
  rw [Submodule.map_equiv_eq_comap_symm]
  exact Submodule.ext fun y ↦ by
    change e.symm y ∈ space D ↔ _
    rw [← mem_space_divisorEquiv e, e.apply_symm_apply]

include e in
/-- The genus is invariant under ground-field algebra equivalence. -/
theorem genus_eq_of_equiv : genus k F = genus k G := by
  have h : (⨆ D, (deg (divisorEquiv e D) + 1 - (ell (divisorEquiv e D) : ℤ)).toNat) =
      genus k G :=
    (divisorEquiv e).toEquiv.iSup_comp (g := fun D ↦ (deg D + 1 - (ell D : ℤ)).toNat)
  simpa only [genus, deg_divisorEquiv, ell_divisorEquiv] using h

end AbcDConjecture.Vojta.Unbounded.Four
