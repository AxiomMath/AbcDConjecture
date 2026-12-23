/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Extending valuation subrings

A map of valuation subrings over a field embedding is local exactly when the
source valuation subring is the pullback of the target. In particular, a
valuation subring extends along any field embedding.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.RZ

open ValuationSubring

variable {K L : Type*} [Field K] [Field L]
variable {A : ValuationSubring K} {B : ValuationSubring L}

/-- A field embedding detects nonunits of a valuation subring pulled back along it. -/
theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]

/-- A ring map between valuation subrings over a field embedding is local if and only
if the source valuation subring is the pullback of the target. -/
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have hg : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 1 4
  rw [hg]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap (B := B) f]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap (B := B) f, he,
      coe_mem_nonunits_iff]
    exact hx

/-- Restrict a field embedding to a ring map between two valuation subrings. -/
def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.2)

@[simp] theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl

instance (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl

/-- Every valuation subring extends along a field embedding. -/
theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩

end AbcDConjecture.Transcendence.RZ
