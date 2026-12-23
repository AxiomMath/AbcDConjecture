/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Top exterior powers of based modules

Exterior powers have bases given by wedges of basis vectors. An exterior power in degree greater
than the cardinality of a finite spanning family is zero.

For a basis indexed by `Fin n`, the wedge of its vectors is the unique basis vector of the `n`th
exterior power. The volume isomorphism sends it to `1`.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence.Wedge

open Module Set
open exteriorPower (ιMulti)

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}

/-- The sole basis vector of the top exterior power is the wedge of the given ordered basis. -/
lemma basis_top_apply (b : Basis (Fin n) R M) (s : powersetCard (Fin n) n) :
    b.exteriorPower n s = ιMulti R n b := by
  have : Subsingleton (powersetCard (Fin n) n) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [powersetCard.card]; simp)).1
  rw [Subsingleton.elim s (powersetCard.ofFinEmbEquiv (OrderIso.refl _).toOrderEmbedding),
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, Equiv.symm_apply_apply]
  rfl

/-- Semilinear maps out of the top exterior power are determined by the wedge of the basis. -/
lemma ext_top (b : Basis (Fin n) R M) {S : Type*} [CommRing S] {N : Type*}
    [AddCommGroup N] [Module S N] {σ : R →+* S} {f g : (⋀[R]^n M) →ₛₗ[σ] N}
    (h : f (ιMulti R n b) = g (ιMulti R n b)) : f = g :=
  (b.exteriorPower n).ext fun s ↦ by rwa [basis_top_apply]

/-- The volume isomorphism sends a wedge of `n` vectors to their determinant in the given basis. -/
def volume (b : Basis (Fin n) R M) : (⋀[R]^n M) ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (exteriorPower.alternatingMapLinearEquiv b.det)
    (LinearMap.toSpanSingleton _ _ (ιMulti R n b))
    (LinearMap.ext_ring (by simp [Basis.det_self]))
    (ext_top b (by simp [Basis.det_self]))

/-- Evaluate volume on a decomposable generator by taking its determinant in the basis. -/
@[simp] lemma volume_wedge (b : Basis (Fin n) R M) (v : Fin n → M) :
    volume b (ιMulti R n v) = b.det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- Inverse volume sends a scalar to that multiple of the wedge of the basis. -/
@[simp] lemma volume_symm_apply (b : Basis (Fin n) R M) (r : R) :
    (volume b).symm r = r • ιMulti R n b := rfl

/-- The volume coordinate times the wedge of the basis recovers the original element. -/
lemma volume_smul (b : Basis (Fin n) R M) (x : ⋀[R]^n M) :
    volume b x • ιMulti R n b = x :=
  (volume b).symm_apply_apply x

end AbcDConjecture.Transcendence.Wedge
