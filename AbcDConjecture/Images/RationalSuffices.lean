/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Images.RationalLocus
public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Transcendence.Arith.Galois
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Vojta.Unbounded.Four.CurveBounds
import AbcDConjecture.Vojta.Unbounded.Four.MinimalException
import AbcDConjecture.Vojta.Unbounded.Four.MinimalExceptionStatement
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import Mathlib.Data.Set.Finite.Lattice

/-! # §6 Remark 6.2: rational sufficiency of the reduced box -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Transcendence.Arith (projectiveHeight)
open Vojta.Unbounded.Four

/-- §6 Remark 6.2: excluding only box curves containing infinitely many rational points
suffices for the estimate over `ℚ`. The entire retained union is relatively closed. -/
public theorem rational_suffices {c : ℝ} (hc : 1 < c) :
    Closed (rationalBoxLocus c) ∧ ∃ A : ℝ, ∀ x, U x → x ∉ rationalBoxLocus c →
      (∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)) →
      projectiveHeight (coords x) ≤ c * rad (⊥ : IntermediateField ℚ qbar) (coords x) + A := by
  classical
  let E := (⊥ : IntermediateField ℚ qbar)
  let pts (p : Poly) := {x ∈ locus p | ∀ i, coords x i ∈ E}
  let keep := {p ∈ bad c | (pts p).Infinite}
  have H := Vojta.Unbounded.minimal_four_term_exception.1.1 c hc
  have hk : keep.Finite := H.finite.subset (fun _ h ↦ h.1)
  constructor
  · let eqn : Poly := ∏ p ∈ hk.toFinset, p
    have he : rationalBoxLocus c = locus eqn := by
      ext x
      change (x ∈ ⋃ p ∈ keep, locus p) ↔ _
      simp only [Set.mem_iUnion, exists_prop, locus, Set.mem_ofPred_eq, eqn, map_prod,
        Finset.prod_eq_zero_iff, hk.mem_toFinset]
      aesop
    rw [he]
    exact closed_locus eqn
  let drop := bad c \ keep
  have hd : drop.Finite := H.finite.subset fun _ h ↦ h.1
  have hdpts : (⋃ p ∈ drop, pts p).Finite := hd.biUnion fun p hp ↦ by
    by_contra hi
    exact hp.2 ⟨hp.1, hi⟩
  let excess (x : Fin 2 → qbar) := projectiveHeight (coords x) - c * rad E (coords x)
  obtain ⟨B, hB⟩ := (hdpts.image excess).bddAbove
  obtain ⟨C, hC⟩ := H.upper 1 one_pos
  refine ⟨max (C * Vojta.Unbounded.cost 1 E) B, fun x hx hxout hxE ↦ ?_⟩
  by_cases hb : x ∈ exceptional c
  · obtain ⟨p, hp, hpx⟩ : ∃ p ∈ bad c, x ∈ locus p := by simpa [exceptional] using hb
    have hn : p ∉ keep := fun h ↦ hxout (Set.mem_iUnion₂.mpr ⟨p, h, hpx⟩)
    have hmem : x ∈ ⋃ p ∈ drop, pts p := Set.mem_iUnion₂.mpr ⟨p, ⟨hp, hn⟩, hpx, hxE⟩
    exact (sub_le_iff_le_add'.mp (hB ⟨x, hmem, rfl⟩)).trans (add_le_add le_rfl (le_max_right _ _))
  · exact (hC E x hx hb hxE).trans (add_le_add le_rfl (le_max_left _ _))

end AbcDConjecture.Images
