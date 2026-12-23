/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ModelHeight
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import AbcDConjecture.Transcendence.Geo.Blowup.Basic
import AbcDConjecture.Transcendence.Geo.Blowup.Construction
import AbcDConjecture.Transcendence.Geo.Blowup.Proper
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Transcendence.Geo.Ideal.Map
import AbcDConjecture.Transcendence.Geo.Ideal.Smooth
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.SFT
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.PeriodRelations.TotalSpace
import AbcDConjecture.Transcendence.PeriodRelations.TotalSpace.Existence
import AbcDConjecture.Vojta.Geometry.Counting.Model
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Proper models extending a line bundle

The tautological section on the total space of a line bundle cuts out the zero section
as an effective Cartier divisor. Spread out and compactify the total space, then blow up
the closure of this divisor to extend its line bundle. The closure of the zero section
in the resulting scheme carries the required model of the original line bundle.
-/

public section

open CategoryTheory AlgebraicGeometry NumberField
open AbcDConjecture.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
  (comp_lineMap id_lineMap lineMap rawMap rawMap_apply)
open AbcDConjecture.Transcendence AbcDConjecture.Transcendence.PeriodRelations
open scoped nonZeroDivisors

namespace AbcDConjecture.Vojta.Geometry.LineModel

variable {X P : Scheme.{0}}

private theorem coord_regular {ι : Type} [Finite ι] {L : ι → Line X}
    (T : Tot L) (i : ι) (x : T.space) :
    T.coord i x ∈ (T.space.presheaf.stalk x)⁰ := by
  obtain ⟨U, hx, u, hu⟩ := Tot.exists_frames L (T.π x)
  obtain ⟨y, -, hy⟩ := Scheme.exists_preimage_of_isPullback
    (T.isPullback_chart U.ι u hu) ⟨_, hx⟩ x rfl
  subst x
  apply mem_nonZeroDivisors_of_injective (f := ((T.chart U.ι u hu).stalkMap y).hom)
    (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.bijective_mapOs (T.chart U.ι u hu) y).injective
  rw [← rawMap_apply, Tot.chart_coord, Pi.mul_apply]
  exact mul_mem ((AbcDConjecture.AlgebraicGeometry.AffineSpace.chart y).coord.mem_nonZeroDivisors i)
    (Pi.isUnit_iff.mp ((u i).isUnit.map _) y).mem_nonZeroDivisors

open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData

private theorem extend_effective [IsLocallyNoetherian P] (f : X ⟶ P)
    [QuasiCompact f] [IsPreimmersion f] {L : Line X}
    {s : Raw X} (hs : L.Reg s) (hr : ∀ x, s x ∈ (X.presheaf.stalk x)⁰) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ P), IsProper p ∧ ∃ g, g ≫ p = f ∧
      ∃ (M : Line Y) (u : (Raw X)ˣ), (L / lineMap g M).Reg (u : Raw X) := by
  obtain ⟨I, hI⟩ := exists_ideal_line hs
  have hc : Cuts I L s := ⟨hs, hI⟩
  have h := hc.isCartier hr
  obtain ⟨Y, p, hp⟩ := exists_isBlowup (I.map f)
  obtain ⟨g, hg⟩ := (hp.universal f (by rwa [comap_map])).exists
  have hc' := (cuts_cartier hp.isCartier).comap g
  rw [← comap_comp, hg, comap_map] at hc'
  obtain ⟨u, hu, -⟩ := hc'.exists_iso hc h
  exact ⟨Y, p, hp.proper (fg (I.map f)), g, hg, _, u, hu⟩

private theorem preimm {Y : Scheme.{0}} (f : X ⟶ P) (g : P ⟶ Y)
    [IsPreimmersion (f ≫ g)] : IsPreimmersion f where
  toSurjectiveOnStalks := SurjectiveOnStalks.of_comp f g
  isEmbedding := .of_comp f.continuous g.continuous (f ≫ g).isEmbedding

/-- A line bundle on an integral proper scheme over a number field extends to an
integral flat proper model over the ring of integers. -/
theorem exists_strict {K : Type} [Field K] [NumberField K]
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (L : Line X) :
    ∃ m : LineModel π L, IsIntegral m.Y ∧ Flat m.base := by
  obtain ⟨T⟩ := TotalSpace.assemblyStepTotExists (fun _ : Unit => L)
  have : IsSFT (T.π ≫ π) := ⟨⟩
  obtain ⟨P, q, hq, f, hf, e⟩ := Model.preimmerse (T.π ≫ π)
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have : QuasiCompact (f ≫ q) := by rw [e]; infer_instance
  have := QuasiCompact.of_comp f q
  obtain ⟨Y, p, hp, g, hg, M, u, hu⟩ :=
    extend_effective f (T.reg ()) (coord_regular T ())
  have : IsPreimmersion (g ≫ p) := hg.symm ▸ hf
  have := preimm g p
  obtain ⟨z, hz, -⟩ := T.universal (𝟙 X) 0 (fun _ => LineBundle.reg_zero _)
  have : IsPreimmersion (z ≫ T.π) := by rw [hz]; infer_instance
  have := preimm z T.π
  obtain ⟨Z, hZ, r, hr, j, pb, k, hk⟩ := Model.takeClosure π (p ≫ q) (z ≫ g) (by
    rw [Category.assoc, ← Category.assoc g, hg, e, Category.assoc,
      ← Category.assoc, hz, Category.id_comp])
  refine ⟨⟨Z, r, hr, j, pb, lineMap k M, Units.map (rawMap z).toMonoidHom u, ?_⟩,
    hZ, Model.flat_pb π r j pb⟩
  have h := hu.pull z
  rw [map_div, ← MonoidHom.comp_apply, ← comp_lineMap, hz,
    id_lineMap, MonoidHom.id_apply, ← MonoidHom.comp_apply,
    ← comp_lineMap, ← hk, comp_lineMap] at h
  exact h

end AbcDConjecture.Vojta.Geometry.LineModel
