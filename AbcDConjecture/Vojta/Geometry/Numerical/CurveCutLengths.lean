/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.Numerical.RestrictionInequalities
public import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions
public import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.Ideal.Multiplicity
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Smooth.Dimension
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Numerical.DiscreteSections
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Length
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Lengths of effective Cartier cuts on curves

The zero scheme of a regular cutting section on a projective curve is finite and discrete.
Its local lengths are exactly the vanishing multiplicities. Hence the total zero count equals
the section dimension of any line on the cut over an algebraically closed field.
-/

public section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry _root_.CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw coheight_le_dim length_os_lt_top
  topologicalKrullDim_eq)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (coheight_of_cartier colength_ker)
open scoped ENat

variable {k : Type} [Field k] {X Y : Scheme.{0}}
variable {j : Y ⟶ X} [IsClosedImmersion j] {B : Line X} {s : Raw X}

namespace Cut

variable (hc : Cut j B s)
include hc

/-- A Cartier cut in a projective scheme of dimension at most one is finite and discrete. -/
theorem discrete (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X ≤ 1) :
    DiscreteTopology Y ∧ Finite Y := by
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have hct := hc.toCuts.isCartier fun x =>
    isRegular_iff_mem_nonZeroDivisors.mp (hc.regular x)
  apply discrete_of_dim (j ≫ π)
  rw [topologicalKrullDim_eq, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun y => WithBot.coe_le_coe.mpr
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp ?_)
  rw [zero_add, ← coheight_of_cartier j hct]
  exact WithBot.coe_le_coe.mp ((coheight_le_dim (j y)).trans hdim)

/-- Vanishing multiplicities are supported precisely on the image of the cut. -/
theorem support : Function.support (vanishing s) = Set.range j := by
  ext x
  rw [Function.mem_support, ne_eq, vanishing_eq_zero, hc.unit_iff, not_not]

/-- The multiplicity at a point of the cut is the length of its local ring. -/
theorem vanishing_apply (y : Y) :
    vanishing s (j y) = Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y) := by
  rw [vanishing, ← hc.stalk]
  exact colength_ker j y

variable (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X ≤ 1)
include π hdim

/-- A Cartier cut on a projective curve has finite multiplicities at finitely many closed points. -/
theorem finiteZeros : FiniteZeros s := by
  obtain ⟨_, _⟩ := hc.discrete π hdim
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ π)
  have mem {x : X} (hx : vanishing s x ≠ 0) : x ∈ Set.range j := by
    rw [← hc.support]
    exact hx
  constructor
  · intro x
    by_cases hx : vanishing s x = 0
    · simp [hx]
    · obtain ⟨y, rfl⟩ := mem hx
      rw [hc.vanishing_apply, length_os_lt_top]
      exact fun _ h => (Specializes.eq h).le
  · rw [hc.support]
    exact Set.finite_range _
  · intro x hx
    obtain ⟨y, rfl⟩ := mem hx
    rw [← Set.image_singleton]
    exact j.isClosedEmbedding.isClosedMap _ isClosed_singleton

/-- Over an algebraically closed field, every line on the cut has section dimension equal to
the total vanishing multiplicity of the cutting section. -/
theorem hd_eq_zeros [IsAlgClosed k] (L : Line Y) : hd (j ≫ π) L = zeros s := by
  obtain ⟨_, _⟩ := hc.discrete π hdim
  have := IsProjective.of_isClosedImmersion j
  rw [hd_discrete]
  refine congrArg Int.ofNat (Eq.symm ?_)
  change (∑ᶠ x, (vanishing s x).toNat) = _
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (Set.range j),
    finsum_mem_range j.isClosedEmbedding.injective]
  · exact finsum_congr fun y => congrArg ENat.toNat (hc.vanishing_apply y)
  · intro x hx
    rw [← hc.support]
    exact iff_of_true trivial (support_toNat hx)

end Cut

/-- A nonzero regular section on an integral projective curve has finitely many zeros,
with finite multiplicities, all at closed points. -/
theorem finiteZeros [IsIntegral X] (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 1) (hs : B.Reg s) (h : s ≠ 0) : FiniteZeros s := by
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs h
  exact hc.finiteZeros π hdim

end AbcDConjecture.Vojta.Geometry.Numerical
