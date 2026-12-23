/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Topos.AbCohom
public import AbcDConjecture.Transcendence.Geo.Topos.AbStep
public import AbcDConjecture.Transcendence.Geo.Topos.Godement
public import AbcDConjecture.Transcendence.Geo.Topos.Rpush
public import AbcDConjecture.Transcendence.Geo.Topos.SingleColumns
public import AbcDConjecture.Transcendence.Geo.Topos.SkySplit
public import Mathlib.Algebra.Exact.Basic

/-!
# Acyclicity and column exactness

Acyclicity on a chart and exactness of the corresponding complex of sections.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence
open Function

variable {S : Site} {T : Site}

namespace CxSh.AsSingle
variable {X : CxSh S} {m i : ℤ} {A : AbSh S}
variable (a : X.AsSingle m A)

lemma bdry_iff (U : Sh S) (n : ℕ) (h : ((n + 1 : ℕ) : ℤ) + m = i)
    (x : (X.cochains U).E i) :
    (X.cochains U).Bdry x ↔ ∃ y, A.δ U n y = a.col U (n + 1) h x := by
  have g : (n : ℤ) + m + 1 = i := by omega
  rw [Cx.bdry_iff g]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_, (a.col_d n rfl g y).symm⟩
  · rintro ⟨y,e⟩
    obtain ⟨y,rfl⟩ := (a.col U n rfl).surjective y
    exact ⟨y, (a.col U (n + 1) h).injective ((a.col_d n rfl g y).trans e)⟩

include a in
lemma vanishes_iff (U : Sh S) (n : ℕ) (h : ((n + 1 : ℕ) : ℤ) + m = i) :
    Subsingleton ((X.cochains U).H i) ↔ Exact (A.δ U n) (A.δ U (n + 1)) := by
  rw [Cx.exact_iff]
  constructor
  · intro hvan y
    constructor
    · obtain ⟨x,rfl⟩ := (a.col U (n + 1) h).surjective y
      exact fun hx => (a.bdry_iff U n h x).mp (hvan x ((a.cycle_iff _ h x).mpr hx))
    · rintro ⟨z,rfl⟩
      exact A.δ_δ ..
  · exact fun he x hx => (a.bdry_iff U n h x).mpr ((he _).mp ((a.cycle_iff _ h x).mp hx))

end CxSh.AsSingle
namespace AbSh

lemma acyclicOn_iff_exactOn (A : AbSh S) (U : Sh S) :
    A.AcyclicOn U ↔ A.ExactOn U := by
  constructor
  · intro ha n
    exact ((A.asSingle 0).vanishes_iff U n (add_zero _)).mp (ha _ (by omega))
  · intro he i hi
    exact ((A.asSingle 0).vanishes_iff U (i.toNat - 1) (i := i) (by omega)).mpr (he _)

variable {A : AbSh S} {U : Sh S}

lemma ExactOn.acyclicOn (h : A.ExactOn U) : A.AcyclicOn U :=
  (acyclicOn_iff_exactOn A U).mpr h

end AbSh

end AbcDConjecture.Transcendence
