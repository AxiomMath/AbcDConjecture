/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Vanishing.Extract
public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Weight
import AbcDConjecture.ABC.Witt.Bounds
import AbcDConjecture.ABC.Witt.Eval
import AbcDConjecture.ABC.Witt.Ops
import AbcDConjecture.ABC.Witt.Vec
import AbcDConjecture.ABC.Witt.WeightsBasic
import AbcDConjecture.ABC.Witt.WeightsCoeffL
import AbcDConjecture.ABC.Witt.WeightsSubst
import AbcDConjecture.ABC.Witt.WeightsSupport
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Degree bounds for Witt coefficient extraction

Scaling and translating by polynomials in an auxiliary block preserves the weighted degree
bound in the original block, and so does extracting a coefficient from the auxiliary block.
-/

public section

namespace AbcDConjecture.ABC.Vanishing

open MvPolynomial AbcDConjecture.ABC.Witt

variable {p s : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R]
variable {d : ℝ}

private lemma degree_left {τ : Type*} (w : τ → ℝ) (x : W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul, W.slot_map]
  have h : Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl

lemma deg_extract {ι : Type*} {f : WP ι s R} (hf : Deg (wt p) d f)
    (u : W p s (MvPolynomial σ R)) (δ : ι → W p s (MvPolynomial σ R)) (m : σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1 : ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul, W.slot_map, slot_wx, rename_X]
  exact Deg.X le_rfl

end AbcDConjecture.ABC.Vanishing
