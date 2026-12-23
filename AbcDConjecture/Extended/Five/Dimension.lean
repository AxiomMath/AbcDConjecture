/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.Smooth.Dimension
import AbcDConjecture.Vojta.Geometry.Exceptional.BaseChange
import Mathlib.Topology.Inseparable

/-! # Dimension of the scalar-extended strata of Theorem 7.1 -/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Extended

/-- Integral surjections preserve dimension. In the formal proof of Theorem 7.1 this applies to
the projections after base change to the algebraic closure, on both curve and surface strata. -/
public theorem dim_eq_of_integral_surjective
    {X Y : Scheme} (f : X ⟶ Y) [IsIntegralHom f] [Surjective f] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  let := specializationOrder X
  let := specializationOrder Y
  have hm : StrictMono f := by
    intro x y h
    have hs : y ⤳ x := h.le
    exact lt_of_le_of_ne (hs.map f.continuous) fun e ↦
      h.ne (Vojta.eq_of_specializes_of_isIntegralHom f hs e.symm).symm
  have hl (x : X) (y : Y) (e : y < f x) : ∃ z, z < x ∧ f z = y := by
    obtain ⟨z, hz, hzy⟩ := f.isClosedMap.specializingMap (show f x ⤳ y from e.le)
    exact ⟨z, lt_of_le_of_ne hz fun h ↦ e.ne (hzy ▸ congrArg f h), hzy⟩
  rw [AlgebraicGeometry.Scheme.topologicalKrullDim_eq,
    AlgebraicGeometry.Scheme.topologicalKrullDim_eq, Order.krullDim_eq_iSup_height,
    Order.krullDim_eq_iSup_height]
  apply le_antisymm <;> apply iSup_le
  · intro x
    rw [Order.height_eq_of_strictMono f hm hl x]
    exact le_iSup (fun y : Y ↦ (Order.height y : WithBot ℕ∞)) (f x)
  · intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [← Order.height_eq_of_strictMono f hm hl x]
    exact le_iSup (fun z : X ↦ (Order.height z : WithBot ℕ∞)) x

end AbcDConjecture.Extended
