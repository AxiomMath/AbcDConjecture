/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Numerical.PureDimension
public import AbcDConjecture.Vojta.Geometry.Numerical.RestrictionInequalities
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.Bertini
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Proj.Separates
import AbcDConjecture.Transcendence.Geo.Proj.Tautological
import AbcDConjecture.Transcendence.Geo.Smooth.Closed
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Smooth hyperplane sections

A very ample line bundle on a smooth positive-dimensional integral projective scheme over an
infinite field admits a section cutting out a nonempty smooth hypersurface of pure dimension.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.CategoryTheory _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.Transcendence.LineBundle

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k} {d : ℕ}
variable [IsProjective π] {A : Line X} [IsIntegral X]

/-- Bertini supplies a smooth, nonempty effective Cartier cut of codimension one. -/
theorem hyperplane [Infinite k] [Smooth π] (ha : A.IsVeryAmple π)
    (hp : Pure π (d + 1)) :
    ∃ (Z : Scheme.{0}) (_ : Nonempty Z) (j : Z ⟶ X) (_ : IsClosedImmersion j)
      (_ : IsProjective (j ≫ π)) (_ : Smooth (j ≫ π)) (_ : Pure (j ≫ π) d)
      (s : Raw X), Cut j A s := by
  have := IsProjective.isProper π
  have h : SNC π (fun (_ : Empty) => ⊤) := snc_empty.mpr inferInstance
  obtain ⟨ι, _, t, ht, _⟩ := isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  obtain ⟨c, I, hI, hb⟩ := (h.bertini A.reg_zero ht.reg (ht.hasCoords.jetSeparatesAt π)).exists
  let s : Raw X := ∑ i, spCoord π (c i) * t i
  have hs : Cuts I A s := ⟨reg_sum_spCoord π ht.reg c, by simpa only [zero_add] using hI⟩
  have hc : Cut I.subschemeι A s :=
    ⟨⟨hs.reg, by rw [I.ker_subschemeι]; exact hs.stalk⟩, fun x =>
      isRegular_iff_mem_nonZeroDivisors.mpr (hs.regular (hb.isCartier none) x)⟩
  have := IsProjective.of_isClosedImmersion I.subschemeι
  refine ⟨_, ?_, I.subschemeι, inferInstance, inferInstance,
    (hb.stratum_one none I.ker_subschemeι).smooth, ?_, s, hc⟩
  · have : Nontrivial X := nontrivial_of_dim (by rw [hp.dim]; exact_mod_cast Nat.succ_pos d)
    obtain ⟨x, hx⟩ := exists_zero ha hs.reg
    obtain ⟨z, -⟩ := not_not.mp (mt (hc.unit_iff x).mpr hx)
    exact ⟨z⟩
  · intro z
    have hrd := (hb.sncAt (I.subschemeι z)).rdim_stratum_range
      (e := fun _ : Unit => none) (fun _ _ _ => rfl) (by rw [iSup_const]; exact I.ker_subschemeι)
    rw [hp _, Nat.card_unique] at hrd
    exact (Nat.succ.inj hrd).symm

end AbcDConjecture.Vojta.Geometry.Numerical
