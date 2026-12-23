/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Remarks.Fermat.Curves.DiagonalScheme
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Remarks.Fermat.Curves.GeometricProjection
public import AbcDConjecture.Remarks.Fermat.Threshold.Hyperplane
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import AbcDConjecture.Geometry.Plane.GenericSubvariety
import AbcDConjecture.Geometry.Threshold.MarkedLine
import AbcDConjecture.Remarks.CurveHeightBounds
import AbcDConjecture.Remarks.Fermat.PlaneMap.Normalized
import AbcDConjecture.Remarks.Fermat.Threshold.SignedDegree
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Tactic.Linarith

/-! # Genus and degree on diagonal Fermat surfaces -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Plane
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Remarks.Fermat

/-- Lemma 8.2. In every genus and degree `k ≥ 5`, each integral closed curve is a diagonal
line or satisfies `3(2g − 2) ≥ (k − 8)h`. Its positive degree `h` is the degree of the
pulled-back hyperplane bundle on every smooth projective resolution. In the coordinate-zero
and ternary-relation cases, `h` is a positive multiple of `k` and `2g − 2 ≥ (k − 3)h`. -/
public theorem diagonal_or_genus_degree_bound {k : ℕ}
    (hk : 5 ≤ k) {a : Fin 4 → qbarˣ} (Y : Vojta.Curve (signedSurface k a)) :
    0 < signedCurveDegree Y ∧
    (∀ {V : Scheme.{0}} (f : V ⟶ Y.C), Vojta.Resolution (Y.i ≫ signedSurfaceToSpec k a) ∅ f →
      Vojta.degree ((Scheme.Modules.pullback (f ≫ Y.i)).obj (hyperplane k a)) =
        signedCurveDegree Y) ∧
    (∀ l, HasPlaneRelation Y l →
      (∃ e : ℕ, 0 < e ∧ (k : ℤ) * e = signedCurveDegree Y) ∧
        ((k : ℤ) - 3) * signedCurveDegree Y ≤
          2 * (curveGenus (signedSurfaceToSpec k a) Y : ℤ) - 2) ∧
    ((∃ D : DiagonalData k a, Set.range Y.i = Set.range (diagonalLine D)) ∨
      ((k : ℤ) - 8) * signedCurveDegree Y ≤
        3 * (2 * (curveGenus (signedSurfaceToSpec k a) Y : ℤ) - 2)) := by
  classical
  have hk₀ : 0 < k := by omega
  have hh := signedCurveDegree_pos hk₀ Y
  refine ⟨hh, fun f hf ↦ degree_resolution_eq_signedCurveDegree hk₀ Y f hf, ?_, ?_⟩
  · intro l hp
    obtain ⟨⟨V, f, hf⟩, hproj⟩ := finite_projection_of_three_term_relation (by omega : 3 ≤ k) Y l hp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hd, _, _, hg⟩ := hproj f hf
    rw [degree_resolution_eq_signedCurveDegree hk₀ Y f hf] at hd hg
    exact ⟨⟨_, by by_contra! hz; rw [Nat.le_zero.mp hz] at hd; simp_all, hd⟩, hg⟩
  by_cases h : ∃ D : DiagonalData k a, Set.range Y.i ⊆ Set.range (diagonalLine D)
  · obtain ⟨D, hD⟩ := h
    let := Y.integral
    let := Y.closed
    let := Threshold.projectiveLine_integral qbar
    exact Or.inl ⟨D, range_eq_of_closed_of_dim_eq (IsClosedImmersion.isClosedEmbedding Y.i)
      (IsClosedImmersion.isClosedEmbedding (diagonalLine D)) Y.dim
      (Threshold.projectiveLine_dim qbar) hD⟩
  · have hb := (signedCurve_uniform_slope fullSpanCurveBounds hk Y (fun D hD ↦ h ⟨D, hD⟩)).2
    have hq := (le_div_iff₀ (Int.cast_pos.mpr hh)).mp hb
    right
    exact_mod_cast (show ((k : ℚ) - 8) * (signedCurveDegree Y : ℚ) ≤
        3 * (2 * (curveGenus (signedSurfaceToSpec k a) Y : ℚ) - 2) by linarith only [hq])

end AbcDConjecture.Remarks.Fermat
