/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Geometry.OpenHeight.ClosedPoints
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Counting.Model
import AbcDConjecture.Vojta.Geometry.Counting.Truncation
import AbcDConjecture.Vojta.Geometry.Exceptional.Locus
import AbcDConjecture.Vojta.Geometry.Height.HeightAndCounting
import AbcDConjecture.Vojta.Geometry.OpenHeight.GeometricMargin
import all AbcDConjecture.Vojta.Geometry.OpenHeight.NoetherianDescent
import AbcDConjecture.Vojta.Geometry.OpenHeight.PatchBounds
import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic

/-!
# The closed-point inequality from geometric effectivity

The rational margin is tested on geometric resolutions. For each integral closed subscheme
meeting the geometric open, a resolution exists and the effectivity descends to it. A Weil
height for its log canonical line and a strict counting model give the arithmetic inputs for
the uniform patch bound.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (pt)

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

attribute [local instance] AbcDConjecture.AlgebraicGeometry.IsProjective.isProper

/-- The truncated height bound implies the uniform open height bound on points over their
residue fields. The slope threshold supplies a single effective rational margin, and the
result retains the original counting model and relative degree cutoff. -/
public theorem closedPointOpenHeightBound_of_truncatedBound (T : ClosedPointTruncatedBound) :
    ClosedPointOpenHeightBound := by
  intro K _ _ X π hp _ hdim D hD hne hPair H A hrep hamp hH hHweil M r hr c hc hct
  obtain ⟨a, b, -, hb, hca, -, hmargin⟩ :=
    exists_uniform_qEff_margin π hp hdim hD hne hPair hrep hamp hc hct
  have := (Comparison.projective_iff π).mp hp
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  apply openHeightBound_of_truncatedBound T π hp hD (hrep.ample_iff.mp hamp) hHweil M hr hb hca
  · intro Y _ _ i _ hi
    have hDi := hD.preimage i.continuous
    have hproper : i ⁻¹' D ≠ Set.univ := fun e => hi (Set.univ_subset_iff.mp
      (e.symm.subset.trans (Set.preimage_mono (Exceptional.boundary_subset_exceptionalLocus π))))
    obtain ⟨V, f, h⟩ := exists_resolves (i ≫ π) hDi hproper
    have hf := (Comparison.resolution_iff hDi).mpr h
    exact ⟨V, f, hf, hmargin i hi f hf⟩
  · intro Y V i _ f hf
    let g := f ≫ i
    have := hf.1
    have : Projective (g ≫ π) := by simpa only [g, Category.assoc] using hf.2.2.1
    have := (Comparison.projective_iff (g ≫ π)).mp this
    exact exists_isWeil (g ≫ π) _
  · intro Y V i _ f hf
    let g := f ≫ i
    have := hf.1
    have : Projective (g ≫ π) := by simpa only [g, Category.assoc] using hf.2.2.1
    have := (Comparison.projective_iff (g ≫ π)).mp this
    obtain ⟨N, -, -, -⟩ := Model.strict_model (g ≫ π) M.S₀
    obtain ⟨C, hC⟩ := M.pull N g hD
    refine ⟨N, C, ?_⟩
    intro F _ _ _ v hv
    have h := hC (⟨v.val⟩ : pt V F) hv
    change |countingValue N (g ⁻¹' D) ⟨v.val⟩ - countingValue M D
      ⟨(pushforwardPt g v).val⟩| ≤ C at h
    rw [countingValue_eq N (g ⁻¹' D) v, countingValue_eq M D (pushforwardPt g v)] at h
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans h)

end AbcDConjecture.Vojta.Geometry.OpenHeight
