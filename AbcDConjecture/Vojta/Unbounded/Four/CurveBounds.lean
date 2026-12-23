/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.ABC.LogRootDiscriminant
import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
import AbcDConjecture.Vojta.Unbounded.FieldTerms
import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.Lattice

/-!
# The per-curve criterion for the exceptional locus

Curves that fail the numerical test satisfy a height estimate; curves that pass have unbounded
excess over a fixed field. The latter curves form the minimal closed exception when their union is
closed and the bound holds outside it.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Transcendence.Arith (projectiveHeight)
open MvPolynomial

/-- The estimates on individual curves and the forcing condition on exceptional curves. -/
structure Criterion (c : ℝ) : Prop where
  /-- A curve that fails the numerical test satisfies the height estimate on its locus. -/
  good (s : Curve) : ¬Box c s → Estimate c (locus s.poly)
  /-- A curve that passes the numerical test has unbounded excess over a fixed field. -/
  forced (s : Curve) : Box c s → Forced c s

variable {c : ℝ}

namespace Estimate

/-- A height estimate restricts to a subset. -/
lemma subset {S T} (e : Estimate c T) (h : S ⊆ T) : Estimate c S := by
  intro u hu
  obtain ⟨C, e⟩ := e u hu
  exact ⟨C, fun E _ x hx hx' ↦ e E x hx (h hx')⟩

/-- The empty set satisfies the height estimate. -/
lemma empty : Estimate c ∅ := by
  intro _ _
  exact ⟨0, fun _ _ _ _ hx ↦ hx.elim⟩

/-- Height estimates on two sets combine on their union by taking the larger constant. -/
lemma union {S T} (e : Estimate c S) (e' : Estimate c T) : Estimate c (S ∪ T) := by
  intro u hu
  obtain ⟨C, h⟩ := e u hu
  obtain ⟨C', h'⟩ := e' u hu
  refine ⟨max C C', fun E _ x hx hx' hE ↦ ?_⟩
  have h0 : 0 ≤ cost u E := by
    rw [cost_eq_discr]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (add_nonneg zero_le_one (ABC.logRootDiscriminant_nonneg E))
  rcases hx' with hx' | hx'
  · exact (h E x hx hx' hE).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) h0))
  · exact (h' E x hx hx' hE).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) h0))

end Estimate

/-- The zero locus of a plane polynomial is relatively closed in the boundary complement. -/
lemma closed_locus (p : Poly) : Closed (locus p) := by
  refine ⟨{p}, ?_⟩
  ext x
  simp [locus]

/-- A nonzero plane polynomial does not vanish everywhere on the boundary complement. -/
lemma avoiding {p : Poly} (hp : p ≠ 0) : ∃ x, U x ∧ x ∉ locus p := by
  let f : Poly := -1 - X 0 - X 1
  have hf : f ≠ 0 := by
    intro h
    simpa [f] using congrArg (eval (0 : Fin 2 → qbar)) h
  have hn : X 0 * X 1 * f * p ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) hf) hp
  rw [Ne, MvPolynomial.funext_iff, not_forall] at hn
  obtain ⟨x, hx⟩ := hn
  rw [map_zero] at hx
  simp only [f, map_mul, eval_X, map_sub, map_neg, map_one,
    ← ne_eq, mul_ne_zero_iff] at hx
  refine ⟨x, fun i ↦ ?_, fun h ↦ hx.2 h.2⟩
  fin_cases i
  · exact one_ne_zero
  · exact hx.1.1.1
  · exact hx.1.1.2
  · exact hx.1.2

/-- Every curve passing the numerical test lies in the exceptional locus. -/
lemma exceptional_mk {s : Curve} (hs : Box c s) : locus s.poly ⊆ exceptional c :=
  Set.subset_biUnion_of_mem (show s.poly ∈ bad c from ⟨s, hs, rfl⟩)

/-- Any point of the exceptional locus lies on a curve passing the numerical test. -/
lemma exceptional_out {x} (hx : x ∈ exceptional c) :
    ∃ s : Curve, Box c s ∧ x ∈ locus s.poly := by
  obtain ⟨_, ⟨s, hs, rfl⟩, hx⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨s, hs, hx⟩

namespace Criterion

variable (h : Criterion c)

include h

/-- Every relatively closed set outside which the estimate holds contains the exceptional locus. -/
lemma minimal {Z} (hZ : Closed Z) (e : Estimate c Zᶜ) :
    exceptional c ⊆ Z := by
  obtain ⟨ps, rfl⟩ := hZ
  obtain ⟨C, hC⟩ := e 1 one_pos
  intro y hy
  obtain ⟨s, hs, hy⟩ := exceptional_out hy
  obtain ⟨E, hE, he⟩ := h.forced s hs
  refine ⟨hy.1, fun p hp ↦ ?_⟩
  by_contra hn
  obtain ⟨x, ⟨hx, hx'⟩, hmem, hlt⟩ := he (C * cost 1 E) p
    ⟨y, hy, fun h ↦ hn h.2⟩
  exact hlt.not_ge (hC E x hx.1 (fun h ↦ hx' ⟨h.1, h.2 p hp⟩) hmem)

/-- Every nonempty basic open of the exceptional locus is infinite. -/
lemma no_isolated (p : Poly) (hne : (exceptional c \ locus p).Nonempty) :
    (exceptional c \ locus p).Infinite := by
  obtain ⟨y, hy, hy'⟩ := hne
  obtain ⟨s, hs, hy⟩ := exceptional_out hy
  obtain ⟨E, hE, he⟩ := h.forced s hs
  intro hf
  let excess x := projectiveHeight (coords x) - c * rad E (coords x)
  obtain ⟨M, hM⟩ := (hf.image excess).bddAbove
  obtain ⟨x, ⟨hx, hx'⟩, _, hlt⟩ := he M p ⟨y, hy, hy'⟩
  have hle : excess x ≤ M := hM ⟨x, ⟨exceptional_mk hs hx, hx'⟩, rfl⟩
  exact hlt.not_ge (sub_le_iff_le_add'.mp hle)

end Criterion

end AbcDConjecture.Vojta.Unbounded.Four
