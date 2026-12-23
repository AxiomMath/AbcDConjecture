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
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Threshold.ProjBaseChange
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts

/-! # Projectivity of the ambient projective space -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.Threshold

namespace AbcDConjecture.Plane

/-- The polynomial Proj over `K` is the product of `Spec K` with projective space over
`ℤ`, since the coefficient-change diagram is Cartesian over a terminal scheme. -/
theorem projectiveSpace_projective (K : Type) [Field K] :
    Vojta.Projective (projectiveSpaceToSpec K) := by
  let g := ProjCoefficientChange.coeffProj (algebraMap ℤ K) (Fin 4)
  let h := (proj_map_isPullback (Fin 4) (algebraMap ℤ K)).flip
  refine ⟨Fin 4, inferInstance, g, ?_⟩
  let b : IsLimit (BinaryFan.mk (projectiveSpaceToSpec K) g) :=
    isProductOfIsTerminalIsPullback _ _ _ _ specZIsTerminal h.isLimit
  let e := b.conePointUniqueUpToIso (prodIsProd (Spec (.of K)) _)
  have hh : e.hom = prod.lift (projectiveSpaceToSpec K) g := by
    apply prod.hom_ext
    · simpa using b.conePointUniqueUpToIso_hom_comp (prodIsProd (Spec (.of K)) _)
        ⟨WalkingPair.left⟩
    · simpa using b.conePointUniqueUpToIso_hom_comp (prodIsProd (Spec (.of K)) _)
        ⟨WalkingPair.right⟩
  rw [← hh]
  infer_instance

end AbcDConjecture.Plane
