/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
public import Mathlib.Data.Matrix.Mul
import AbcDConjecture.ABC.Witt.Bounds
import AbcDConjecture.ABC.Witt.Eval
import AbcDConjecture.ABC.Witt.Ops
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Substitution in a Witt frame

Pullback by a frame matrix commutes with evaluation and preserves the weighted degree bound.
-/

public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount

open AbcDConjecture.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] {α R : Type} [Fintype α] [CommRing R]

lemma waeval_pull {A : Type*} [CommRing A] [Algebra R A]
    (x : α → W p s A) (m : Matrix α α (W p s R)) (f : WP α s R) :
    waeval x (pull m f) = waeval ((m.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]

lemma deg_pull (m : Matrix α α (W p s R)) {d : ℝ} {f : WP α s R}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull m f) := by
  refine hf.waeval_wt fun i => ?_
  rw [← zero_add (1 : ℝ)]
  exact WDeg.sum fun _ _ => WDeg.map_C.mul WDeg.wx

end AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount
