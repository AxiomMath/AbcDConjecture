/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton
import AbcDConjecture.Sparse.WidthGeometry.WeightLinear
import AbcDConjecture.Sparse.WidthGeometry.Spread
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Positivity of full-dimensional lattice width -/

namespace AbcDConjecture.Sparse

/-- Preparatory fact for Theorem 5: a full-dimensional support in a positive-dimensional
ambient space has positive affine width. -/
public theorem polyWidth_pos {n : ℕ} {R : Type*}
    [CommSemiring R] (f : MvPolynomial (Fin n) R) (hn : 0 < n) (h : newtonDim f = n) :
    0 < polyWidth f := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  have hones : (fun _ : Fin n ↦ (1 : ℤ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  obtain ⟨w, hw, heq⟩ := Nat.sInf_mem (s := {z : ℕ | ∃ w : Fin n → ℤ,
    w ≠ 0 ∧ weightSpread f.support (Finsupp.weight w) = z}) ⟨_, _, hones, rfl⟩
  change 0 < sInf _
  rw [← heq, Nat.pos_iff_ne_zero]
  intro hz
  obtain ⟨c, hc⟩ := (weightSpread_eq_zero_iff _ _).mp hz
  have hker := vectorSpan_le_ker_weightLinear f w hc
  have htop : vectorSpan ℝ (newtonPolytope f) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by simpa [newtonDim] using h)
  rw [htop] at hker
  apply hw
  ext i
  have hzero : weightLinear w (Pi.single i 1) = 0 := hker Submodule.mem_top
  simpa [weightLinear_single] using hzero

end AbcDConjecture.Sparse
