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
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Order.Filter.Cofinite
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.Normalization
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Points of plane curves via places

Every point in the locus lifts to a place. Away from finitely many places, taking residues
lands in the locus, and a polynomial vanishes at infinitely many such reductions exactly
when it is divisible by the curve equation.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.Four.Curve

open AbcDConjecture.Transcendence (qbar)
open MvPolynomial Filter

variable (s : Curve)

private lemma res_f [PlaceTheory.{0, 0} qbar] (P : Place qbar s.Fn)
    (hr : ∀ i, P.Reg (s.χ i)) : P.res ∘ s.f = coords (P.res ∘ s.χ) := by
  funext i
  have h := P.res_mv hr (coords X i)
  rw [map_coords, map_coords,
    show aeval s.χ ∘ X = s.χ from funext (aeval_X _),
    show eval _ ∘ X = P.res ∘ s.χ from funext fun _ ↦ eval_X ..] at h
  exact h

/-- Every point of the locus is the residue tuple of some place of the function field. -/
lemma exists_lift {x : Fin 2 → qbar} (hx : x ∈ locus s.poly) :
    ∃ P : Place qbar s.Fn, P.res ∘ s.f = coords x := by
  let g := Ideal.Quotient.liftₐ s.ideal (aeval x) fun q hq ↦ by
    rw [aeval_eq_eval]
    exact (locus_subset_of_dvd (Ideal.mem_span_singleton.mp hq) hx).2
  let j := IsScalarTower.toAlgHom qbar s.CoordRing s.Fn
  obtain ⟨P, hP⟩ := exists_extends (k := qbar) (F := s.Fn) (A := s.CoordRing)
    j (IsFractionRing.injective s.CoordRing s.Fn) g
  refine ⟨P, funext fun i ↦ ?_⟩
  have h := (hP (Ideal.Quotient.mk s.ideal (coords X i))).2
  have hj : j (Ideal.Quotient.mk s.ideal (coords X i)) = aeval s.χ (coords X i) :=
    (s.aeval_apply _).symm
  rw [hj] at h
  change P.res (aeval s.χ (coords X i)) = aeval x (coords X i) at h
  rw [map_coords, map_coords, show aeval s.χ ∘ X = s.χ from funext (aeval_X _),
    show aeval x ∘ X = x from funext (aeval_X _)] at h
  exact h

section Support

variable [FinitenessOfSupport.{0, 0} qbar]

private lemma eventually_reg_χ :
    ∀ᶠ P : Place qbar s.Fn in cofinite, ∀ i, P.Reg (s.χ i) :=
  eventually_all.mpr fun _ ↦ eventually_reg _

/-- At all but finitely many places, the residues give a point of the locus and its
homogeneous coordinates. -/
lemma eventually_res :
    ∀ᶠ P : Place qbar s.Fn in cofinite, P.res ∘ s.χ ∈ locus s.poly ∧
      P.res ∘ s.f = coords (P.res ∘ s.χ) := by
  have hn : ∀ᶠ P : Place qbar s.Fn in cofinite, ∀ i, P.res (s.f i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (s.f_ne_zero i)
  filter_upwards [eventually_reg_χ s, hn] with P hr hn
  refine ⟨⟨?_, ?_⟩, res_f s P hr⟩
  · unfold U
    rw [← res_f s P hr]
    exact hn
  · rw [← P.res_mv hr, s.aeval_poly, P.res_zero]

end Support

variable [DivisorTheory.{0, 0} qbar]

/-- Vanishing at infinitely many residue tuples is equivalent to divisibility by the equation. -/
lemma frequently_res_iff (p : Poly) :
    (∃ᶠ P : Place qbar s.Fn in cofinite, eval (P.res ∘ s.χ) p = 0) ↔ s.poly ∣ p := by
  constructor
  · contrapose
    intro hd
    rw [not_frequently]
    rw [← s.aeval_ker] at hd
    filter_upwards [eventually_reg_χ s, eventually_res_ne_zero hd] with P hr hn
    rwa [← P.res_mv hr]
  · intro hd
    exact s.eventually_res.frequently.mono fun _ h ↦ (locus_subset_of_dvd hd h.1).2

/-- If every point of the curve locus lies in the zero locus of `p`, its equation divides `p`. -/
lemma dvd_of_locus_subset {p : Poly} (h : locus s.poly ⊆ locus p) : s.poly ∣ p :=
  (s.frequently_res_iff p).mp
    (s.eventually_res.frequently.mono fun _ hP ↦ (h hP.1).2)

end AbcDConjecture.Vojta.Unbounded.Four.Curve
