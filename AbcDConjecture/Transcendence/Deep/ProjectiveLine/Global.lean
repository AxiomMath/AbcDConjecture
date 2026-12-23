/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # The affine adjunction on unbundled rings

The global-sections adjunction computes morphisms to an affine scheme even when
its source is not affine. We use the naturality of its ring map for blowup charts.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace AbcDConjecture.AlgebraicGeometry.Sp

universe u

variable {X Y : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]

/-- The global-sections/spectrum adjunction for an unbundled target ring. -/
def adj : (X ⟶ Sp R) ≃ (R →+* Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (.op (.of R))).symm.trans <|
    (opEquiv _ (.op (CommRingCat.of R))).trans <|
      ConcreteCategory.homEquiv (X := CommRingCat.of R) (Y := Γ(X, ⊤))

@[simp] lemma adj_comp_map (f : X ⟶ Sp S) (g : R →+* S) (r : R) :
    adj (f ≫ map g) r = adj f (g r) :=
  congrArg f.appTop (ConcreteCategory.congr_hom
    (_root_.AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g)).symm r)

@[simp] lemma adj_toSpecΓ :
    adj (R := Γ(X, ⊤)) X.toSpecΓ = RingHom.id _ := by
  apply adj.symm.injective
  rw [Equiv.symm_apply_apply]
  change X.toSpecΓ = X.toSpecΓ ≫ map (RingHom.id _)
  rw [map_id]
  exact (Category.comp_id X.toSpecΓ).symm

end AbcDConjecture.AlgebraicGeometry.Sp
