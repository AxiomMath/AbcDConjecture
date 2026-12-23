/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Comonad.Algebra
public import AbcDConjecture.Transcendence.Deep.Comonad.Basic
public import AbcDConjecture.Transcendence.Geo.Cx.Actions
public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.Cx.Exact
public import AbcDConjecture.Transcendence.Geo.Topos.AbArrow
public import AbcDConjecture.Transcendence.Geo.Topos.AbCohom
public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.AbSingle
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Linear
public import AbcDConjecture.Transcendence.Geo.Topos.SingleColumns
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.AbShift
public import AbcDConjecture.Transcendence.Geo.Topos.GodExact

/-!
# Cohomology long exact sequence for abelian sheaves

`AbSh.ShortExact.connOn`, `conn`, `lesOn`, `les`.
Boundary takes the differential of a lift, with positive sign.
It is unchanged under the `AbShift` identification for other
single - degree placements.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.AbSh
open Function

variable {S : Site} {T : Site}
variable {K : Type*} [Ring K] {i j : ℤ}
variable {U : Sh S} {V : Sh T} {U' : Sh S}
variable {A : AbSh S} {B : AbSh S} {C : AbSh S}
variable {f : A.Hom B} {g : B.Hom C}

namespace ShortExact

variable (s : ShortExact f g)

def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : C.HOn U i →+ A.HOn U j :=
  ((s.single 0).onCochains U).δ h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : C.H i →+ A.H j :=
  s.connOn _ h

lemma lesOn (U : Sh S) : Cx.LES (f.HOn U) (g.HOn U) (s.connOn U) :=
  ((s.single 0).onCochains U).les

lemma les : Cx.LES f.H g.H s.conn := s.lesOn _

section
variable [A.Scalar K] [B.Scalar K] [C.Scalar K]
variable (hf : f.Linear K) (hg : g.Linear K)
include hf hg

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (r : K) (x) :
    s.connOn U h (r • x) = r • s.connOn U h x :=
  ((s.single 0).onCochains U).δ_smul
    ((hf.single 0).onCochains U) ((hg.single 0).onCochains U) h r x

lemma conn_smul (h : i + 1 = j) (r : K) (x) :
    s.conn h (r • x) = r • s.conn h x :=
  s.connOn_smul hf hg _ h r x

def connOnLinear (U : Sh S) (h : i + 1 = j) : C.HOn U i →ₗ[K] A.HOn U j :=
  ⟨s.connOn U h, s.connOn_smul hf hg U h⟩

def connLinear (h : i + 1 = j) : C.H i →ₗ[K] A.H j :=
  ⟨s.conn h, s.conn_smul hf hg h⟩

@[simp] lemma connOnLinear_apply (U : Sh S) (h : i + 1 = j) (x) :
    s.connOnLinear hf hg U h x = s.connOn U h x := rfl

@[simp] lemma connLinear_apply (h : i + 1 = j) (x) :
    s.connLinear hf hg h x = s.conn h x := rfl

end

/-! ## Naturality -/

/-! ## Single shifts -/

/-! ## Acyclicity -/

include s

lemma surjective_HOn_of_acyclicOn (hA : A.AcyclicOn U) (i : ℤ) :
    Surjective (g.HOn U i) := by
  by_cases hi : i < 0
  · exact fun _ => ⟨0,(C.HOn_neg U hi).allEq ..⟩
  · exact Cx.surj_of_exact_zero ((s.lesOn U).right rfl) (hA _ (by omega))

lemma surjective_onSection_of_acyclicOn (hA : A.AcyclicOn U) :
    Surjective (g.onSection U) := by
  intro t
  obtain ⟨y, e⟩ := s.surjective_HOn_of_acyclicOn hA 0 (C.hZeroOn U t)
  obtain ⟨u, rfl⟩ := (B.hZeroOn U).surjective y
  exact ⟨u,(C.hZeroOn U).injective (by rwa [← g.HOn_hZeroOn])⟩

end ShortExact

/-! ## Isomorphisms -/

lemma Hom.bijective_HOn (f : A.Hom B) (U : Sh S)
    (h : ∀ p, U p → Bijective (f.app p)) (i : ℤ) :
    Bijective (f.HOn U i) :=
  (f.single 0).qiso_onCochains U (fun p x => Cx.Hom.qiso_of_bijective _ fun j =>
    ⟨Cx.single.map_f_injective 0 j _ (h p x).1, Cx.single.map_f_surjective 0 j _ (h p x).2⟩) i

lemma Hom.bijective_H (f : A.Hom B) (h : ∀ p, Bijective (f.app p)) (i : ℤ) :
    Bijective (f.H i) :=
  f.bijective_HOn _ (fun p _ => h p) i

/-! ## Low connecting homomorphism -/

/-- Class in degree one (used when `δ1 z = 0`). -/
def clLow (A : AbSh S) (z : A.D1) : A.H 1 :=
  (A.single 0).Rsections.cl (((A.asSingle 0).low1 (i := 1) rfl).symm z)

private lemma cycle_low1_symm {z : A.D1} (hz : A.δ1 z = 0) :
    (A.single 0).Rsections.Cycle (((A.asSingle 0).low1 (i := 1) rfl).symm z) := by
  rw [(A.asSingle 0).cycle_iff_low1 (i := 1) rfl, AddEquiv.apply_symm_apply]
  exact hz

lemma clLow_add {z z' : A.D1} (hz : A.δ1 z = 0) (hz' : A.δ1 z' = 0) :
    A.clLow (z + z') = A.clLow z + A.clLow z' := by
  rw [clLow, map_add]
  exact Cx.cl_add (cycle_low1_symm hz) (cycle_low1_symm hz')

lemma clLow_eq_zero {z : A.D1} (hz : A.δ1 z = 0) :
    A.clLow z = 0 ↔ ∃ t, A.δ0 t = z := by
  let e : (0 : ℤ) + 1 = 1 := rfl
  rw [clLow, Cx.cl_eq_zero (cycle_low1_symm hz), Cx.bdry_iff e]
  constructor
  · rintro ⟨t, h⟩
    exact ⟨(A.asSingle 0).low0 t, by
      rw [← (A.asSingle 0).low1_d e, h, AddEquiv.apply_symm_apply]⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t, rfl⟩ := (A.asSingle 0).low0.surjective t
    exact ⟨t, by rw [← (A.asSingle 0).low1_d e, AddEquiv.symm_apply_apply]⟩

lemma Arrow.H_clLow {D : AbSh T} (u : A.Arrow D) {z : A.D1} (hz : A.δ1 z = 0) :
    u.H 1 (A.clLow z) = D.clLow (u.d1 z) := by
  change (u.single 0).rg.H 1 _ = _
  rw [clLow, Cx.Hom.H_cl _ (cycle_low1_symm hz), clLow]
  refine congrArg _ (((D.asSingle 0).low1 (i := 1) rfl).injective ?_)
  rw [(A.asSingle 0).low1_arrow _ _ _ (asSingle_arrow u 0),
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

lemma Hom.H_clLow (f : A.Hom B) {z : A.D1} (hz : A.δ1 z = 0) :
    f.H 1 (A.clLow z) = B.clLow (f.d1 z) := by
  rw [← arrow_H, Arrow.H_clLow _ hz, arrow_d1]

attribute [local implicit_reducible] Sh.const

end AbcDConjecture.Transcendence.AbSh
