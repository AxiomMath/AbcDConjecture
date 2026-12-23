/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.CenterRing
public import AbcDConjecture.Vojta.Geometry.Height.Ultrapoint
public import AbcDConjecture.Vojta.Geometry.Height.WeilProperties
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import AbcDConjecture.Vojta.Geometry.Scheme.Separated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Stalk

/-!
# Centers of ultrasequences of points at varying places

An ultrapoint extends across the valuation ring of adelically bounded elements when the
scheme is proper over a number field. The support of the extension is a center, and uniqueness
of extensions on separated schemes gives the corresponding specialization criterion.
-/

public section

open CategoryTheory AlgebraicGeometry Filter Topology
open AbcDConjecture.Transcendence.Arith
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type} (u : Ultrafilter ι) {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (v : ∀ i, Place (F i))

/-- Elements of a fixed number field, mapped to the factors by any sequence of field embeddings,
are adelically bounded in the ultraproduct. -/
lemma mk_apply_mem_centerRing (g : ∀ i, K →+* F i) (b : K) :
    Ultrafield.mk (fun i => g i b) ∈ centerRing u v := by
  rw [mk_mem_centerRing]
  obtain ⟨C, hC⟩ := exists_abv_placeBound b
  exact ⟨C, Eventually.of_forall fun i => by simpa using hC ((v i).comap (g i))⟩

namespace IsUltrapoint

variable {X : Scheme.{0}} {u v} {x : ∀ i, pt X (F i)} {a : pt X (Ultrafield u F)}

/-- Properness extends the ultrapoint uniquely to the center ring. -/
lemma exists_extension (ha : IsUltrapoint u x a) (π : X ⟶ Sp K) [IsProper π] :
    ∃! y : pt X (centerRing u v), y.map (centerRing u v).subtype = a := by
  have hbase (b : K) : (Hom.pt π a).toRingHom b ∈ centerRing u v := by
    rw [← Hom.eval_spCoord, ha.eval (Hom.regAt_spCoord π b _)]
    simpa only [Hom.eval_spCoord] using
      mk_apply_mem_centerRing u v (fun i => (Hom.pt π (x i)).toRingHom) b
  obtain ⟨y, hy, hu⟩ := extends_affine (centerRing u v) π a.hom hbase
  refine ⟨⟨y⟩, pt.ext hy, fun z hz => pt.ext (hu z.hom ?_)⟩
  exact congrArg pt.hom hz

/-- The support of any extension to the center ring is a center. -/
lemma isCenter_of_extension (ha : IsUltrapoint u x a)
    {y : pt X (centerRing u v)} (hy : y.map (centerRing u v).subtype = a) :
    IsCenter u x v y.support := by
  have sp : a.support ⤳ y.support := by
    rw [← hy]
    exact y.specializes_support_map _
  have eq {s : Raw X} (hs : RegAt X y.support s) :
      (y.eval s).val = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : RegAt X a.support s :=
      (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← hy, pt.eval_map_of_reg _ _ _ hs]
    rfl
  refine ⟨ha.support.mono_right sp, fun hs => ?_, fun hs => ?_⟩
  · rw [← mk_mem_centerRing, ← eq hs]
    exact Subtype.property _
  · rw [← isUnit_centerRing (eq hs), pt.eval_def, isUnit_map_iff]

private lemma extension_aux (ha : IsUltrapoint u x a)
    {d : X} (hd : Tendsto (fun i => (x i).support) u (𝓝 d))
    (hb : ∀ {s : Raw X} (_ : RegAt X d s), ∃ C : PlaceBound,
      ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)) :
    ∃ y : pt X (centerRing u v), y.map (centerRing u v).subtype = a ∧
      y.support ⤳ d ∧ (IsCenter u x v d → y.support = d) := by
  have sp := ha.specializes hd
  let f := a.evalOs.comp (X.presheaf.stalkSpecializes sp).hom
  have fac : (ptOs X d).map f = a := by
    have hpt : (ptOs X d).map (X.presheaf.stalkSpecializes sp).hom = ptOs X a.support :=
      pt.ext (Scheme.SpecMap_stalkSpecializes_fromSpecStalk sp)
    rw [← pt.map_map, hpt, pt.ptOs_map_evalOs]
  have eq {s : Raw X} (hs : RegAt X d s) :
      f (s d) = Ultrafield.mk (fun i => (x i).eval s) := by
    have hs' : RegAt X a.support s := (hs.eventually.filter_mono sp).self_of_nhds
    rw [← ha.eval hs', ← fac, pt.eval_map_of_reg, pt.eval_ptOs]
    rwa [pt.support_ptOs]
  let g := f.codRestrict (centerRing u v) (by
    intro b
    obtain ⟨s, hs, rfl⟩ := exists_regAt X b
    rw [eq hs, mk_mem_centerRing]
    exact hb hs)
  refine ⟨(ptOs X d).map g, ?_, ?_, fun h => ?_⟩
  · rw [pt.map_map]
    exact fac
  · simpa only [pt.support_ptOs] using (ptOs X d).specializes_support_map g
  · have : IsLocalHom g := by
      constructor
      intro b hb
      obtain ⟨s, hs, rfl⟩ := exists_regAt X b
      exact (h.unit_iff hs).mpr ((isUnit_centerRing (b := g _) (eq hs)).mp hb)
    rw [pt.support_map, pt.support_ptOs]

/-- Centers are exactly the supports of extensions of the ultrapoint to the center ring. -/
lemma isCenter_iff (ha : IsUltrapoint u x a) (c : X) :
    IsCenter u x v c ↔
      ∃ y : pt X (centerRing u v), y.map (centerRing u v).subtype = a ∧ y.support = c := by
  constructor
  · intro h
    obtain ⟨y, hy, _, e⟩ := ha.extension_aux h.support h.upper
    exact ⟨y, hy, e h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ha.isCenter_of_extension hy

end IsUltrapoint

/-- Centers exist on proper schemes and satisfy the specialization criterion on separated
schemes. -/
theorem centerSpec : CenterSpec where
  exists_center {K} _ _ {X} π _ {ι} u {F} _ _ x v := by
    have := QuasiCompact.compactSpace_of_compactSpace π
    have := quasiSeparatedSpace_of_quasiSeparated π
    obtain ⟨a, ha⟩ := exists_ultrapoint u x
    obtain ⟨y, hy⟩ := (ha.exists_extension (v := v) π).exists
    exact ⟨_, ha.isCenter_of_extension hy⟩
  specializes {X} _ {ι} {u} {F} _ _ {x} {v} {c d} hc hd hb := by
    obtain ⟨a, ha⟩ := exists_ultrapoint_of_tendsto u hd
    obtain ⟨y, hy, rfl⟩ := (ha.isCenter_iff _).mp hc
    obtain ⟨z, hz, sp, _⟩ := ha.extension_aux hd hb
    have e : y = z := pt.ext (pt_unique (centerRing u v).subtype Subtype.val_injective
      (congrArg pt.hom (hy.trans hz.symm)))
    rwa [e]

end AbcDConjecture.Vojta.Geometry
