/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.An.Function
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Complex.Basic
import AbcDConjecture.Transcendence.Geo.Analytic.Conjugate

/-!
# Complex conjugation on points of schemes

Complex conjugation is a continuous involution on absolute complex points, and it
preserves their support in the underlying scheme.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry
open AbcDConjecture.Transcendence.Analytic

namespace AbcDConjecture.AlgebraicGeometry.Scheme.pt

variable {X : Scheme.{0}}

/-- Complex conjugation of a point. -/
def conj (x : Scheme.pt X ℂ) : Scheme.pt X ℂ := x.map (starRingEnd ℂ)

@[simp] theorem conj_conj (x : Scheme.pt X ℂ) : x.conj.conj = x := by
  simp [conj, map_map]

@[simp] theorem support_conj (x : Scheme.pt X ℂ) : x.conj.support = x.support :=
  support_map ..

private theorem eval_conj (x : Scheme.pt X ℂ) (r : Scheme.Raw X) :
    x.conj.eval r = starRingEnd ℂ (x.eval r) := eval_map ..

private theorem antiAt_pt_conj (x : Scheme.pt X ℂ) : AntiAt conj x := by
  rw [antiAt_iff_down, regAt_iff]
  refine .of_forall fun z => ⟨?_, fun r hr => ?_⟩
  · simpa [Function.comp_def] using
      (continuous_support.comp Conjugate.continuous_down).continuousAt (x := z)
  simp only [Function.comp_apply, support_conj] at hr
  simp only [Function.comp_apply, eval_conj]
  exact (hr.holAt_eval.comp_anti antiAt_down).conj

@[fun_prop] theorem continuous_conj : Continuous (conj (X := X)) :=
  continuous_iff_continuousAt.mpr fun x => (antiAt_pt_conj x).continuousAt

end AbcDConjecture.AlgebraicGeometry.Scheme.pt
