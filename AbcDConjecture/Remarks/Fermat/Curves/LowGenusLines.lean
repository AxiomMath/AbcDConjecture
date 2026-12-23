/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Remarks.Fermat.Curves.DiagonalScheme
public import AbcDConjecture.Remarks.Fermat.Curves.Genus
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Remarks.Fermat.Curves.Slope
import AbcDConjecture.Remarks.Fermat.Curves.SmallGenus

/-! # The algebraic surface consequence discussed in Remark 8.2 -/

open AbcDConjecture.Plane
open AbcDConjecture.Transcendence (qbar)

namespace AbcDConjecture.Remarks.Fermat

/-- The surface consequence discussed in Remark 8.2.
In degree at least nine every curve of normalization genus at most one has genus zero
and is exactly the intersection of the two paired linear equations of a diagonal line. -/
public theorem low_genus_curve_eq_diagonal {k : ℕ}
    (hk : 9 ≤ k) {a : Fin 4 → qbarˣ} (Y : Vojta.Curve (signedSurface k a))
    (hg : curveGenus (signedSurfaceToSpec k a) Y ≤ 1) :
    curveGenus (signedSurfaceToSpec k a) Y = 0 ∧
      ∃ D : DiagonalData k a, Set.range Y.i = Set.range (diagonalLine D) ∧
        Set.range Y.i = surfaceZeroLocus k a (diagonalEquation (D.p 0) (D.p 1) D.c) ∩
          surfaceZeroLocus k a (diagonalEquation (D.p 2) (D.p 3) D.d) := by
  obtain ⟨hh, _, _, h | hb⟩ := diagonal_or_genus_degree_bound (by omega : 5 ≤ k) Y
  · obtain ⟨D, hD⟩ := h
    refine ⟨curveGenus_eq_zero_of_diagonal (by omega) Y D hD, D, hD, ?_⟩
    rw [hD]
    exact Set.ext (mem_range_diagonalLine D)
  · have hpos := mul_pos (show 0 < (k : ℤ) - 8 by omega) hh
    omega

end AbcDConjecture.Remarks.Fermat
