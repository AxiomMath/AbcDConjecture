/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Order.KrullDimension
import Mathlib.Order.RelSeries
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sober

/-! # Krull dimension and open covers of schemes -/

public section

open AlgebraicGeometry CategoryTheory Order

namespace AbcDConjecture

private theorem scheme_dimension_as_points (X : Scheme) :
    topologicalKrullDim X = krullDim X :=
  krullDim_eq_of_orderIso irreducibleSetEquivPoints

/-- A dimension bound on each member of an open cover bounds the dimension of the scheme. -/
theorem topologicalKrullDim_le_of_openCover {X : Scheme} (U : X.OpenCover) (d : ℕ)
    (h : ∀ i, topologicalKrullDim (U.X i) ≤ d) : topologicalKrullDim X ≤ d := by
  rw [scheme_dimension_as_points]
  change (⨆ p : LTSeries X, (p.length : WithBot ℕ∞)) ≤ d
  apply iSup_le
  intro p
  let i := U.idx p.head
  have hi : p.head ∈ (U.f i).opensRange := U.covers p.head
  let e := Scheme.homeoOfIso (U.f i).isoOpensRange
  have hrange (j : Fin (p.length + 1)) : p j ∈ (U.f i).opensRange := by
    exact ((Scheme.le_iff_specializes).mp (p.head_le j)).mem_open (U.f i).opensRange.isOpen hi
  let q (j : Fin (p.length + 1)) : U.X i := e.symm ⟨p j, hrange j⟩
  have hq (j : Fin (p.length + 1)) : (U.f i) (q j) = p j := by
    have he := congrArg (fun f : (U.f i).opensRange.toScheme ⟶ X ↦ f ⟨p j, hrange j⟩)
      (U.f i).isoOpensRange_inv_comp
    exact he
  have hmono : StrictMono q := by
    intro j k hjk
    have hle : q j ≤ q k := by
      rw [Scheme.le_iff_specializes, ← (U.f i).isOpenEmbedding.isInducing.specializes_iff, hq, hq]
      exact Scheme.le_iff_specializes.mp (p.monotone hjk.le)
    apply lt_of_le_not_ge hle
    rw [Scheme.le_iff_specializes, ← (U.f i).isOpenEmbedding.isInducing.specializes_iff, hq, hq]
    exact fun he ↦ (p.strictMono hjk).not_ge (Scheme.le_iff_specializes.mpr he)
  have hle := (LTSeries.mk p.length q hmono).length_le_krullDim
  rw [LTSeries.mk_length, ← scheme_dimension_as_points] at hle
  exact hle.trans (h i)

end AbcDConjecture
