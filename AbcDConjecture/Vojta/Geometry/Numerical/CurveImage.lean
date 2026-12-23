/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionCriteria
import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Length

/-! # Numerical classes depend only on the image of a test curve

Two reduced closed immersions with the same image are isomorphic over the ambient scheme.
Pullback under this isomorphism preserves the vanishing multiplicities and hence the degree
relation.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap rawMap_apply)

namespace AbcDConjecture.Vojta.Geometry

open Comparison (Represents coord raw raw_coord raw_reg raw_ne_zero lift_global)

private theorem mult_eq_raw_length {X : Scheme.{0}} {L : X.Modules}
    {K : AbcDConjecture.AlgebraicGeometry.Scheme.Line X}
    (e : L ≅ Bridge.sheaf K) (s : Γ(L, ⊤)) (x : X) :
    mult L s x = Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ Ideal.span {raw e s x}) := by
  exact (Numerical.vanishing_eq_mult_of_frame s (coord e) x (raw_coord e s x trivial)).symm

private theorem exists_section_pull_of_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
    {L : Y.Modules} {M : X.Modules} {K : AbcDConjecture.AlgebraicGeometry.Scheme.Line Y}
    (hL : Represents K L) (hM : Represents (lineMap f K) M)
    (s : Γ(L, ⊤)) (hs : s ≠ 0) : ∃ t : Γ(M, ⊤), t ≠ 0 ∧ zeros M t = zeros L s := by
  obtain ⟨e⟩ := hL
  obtain ⟨e'⟩ := hM
  obtain ⟨t, ht⟩ := lift_global e' ((raw_reg e s).pull f)
  have hb (x : X) : Function.Bijective (f.stalkMap x) :=
    ConcreteCategory.bijective_of_isIso _
  refine ⟨t, (raw_ne_zero e' t).mp ?_, ?_⟩
  · intro hz
    apply (raw_ne_zero e s).mpr hs
    funext y
    obtain ⟨x, rfl⟩ := f.surjective y
    apply (hb x).injective
    change f.stalkMap x (raw e s (f x)) = f.stalkMap x 0
    rw [map_zero, ← rawMap_apply, ← ht, hz]
    rfl
  · unfold zeros
    refine finsum_eq_of_bijective _ ⟨f.isOpenEmbedding.injective, f.surjective⟩ fun x => ?_
    apply congrArg ENat.toNat
    rw [mult_eq_raw_length e', mult_eq_raw_length e, ht, Module.length_quotient,
      Module.length_quotient]
    let g := (f.stalkMap x).hom
    have he : Ideal.span {rawMap f (raw e s) x} = (Ideal.span {raw e s (f x)}).map g := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [he, ← Ideal.coheight_comap_of_surjective g (hb x).surjective,
      Ideal.comap_map_of_bijective g (hb x)]

private theorem isDegree_pull_of_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
    {L : Y.Modules} (hL : IsLine L) {d : ℤ} (h : IsDegree L d) :
    IsDegree ((pullback f).obj L) d := by
  obtain ⟨M, hM, s, t, hs, ht, rfl⟩ := h
  obtain ⟨K, hK⟩ := Comparison.isLine_iff_exists_representation.mp hL
  obtain ⟨N, hN⟩ := Comparison.isLine_iff_exists_representation.mp hM
  have hKN : Represents (lineMap f (K * N)) (tensor ((pullback f).obj L) ((pullback f).obj M)) := by
    rw [map_mul]
    exact (hK.pull f).mul (hN.pull f)
  obtain ⟨s', hs', hsz⟩ := exists_section_pull_of_iso f (hK.mul hN) hKN s hs
  obtain ⟨t', ht', htz⟩ := exists_section_pull_of_iso f hN (hN.pull f) t ht
  exact ⟨_, (hN.pull f).line, s', t', hs', ht', by rw [hsz, htz]⟩

/-- Pullback along an isomorphism of schemes preserves the degree relation. -/
public theorem isDegree_pull_iso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
    {L : Y.Modules} (hL : IsLine L) (d : ℤ) :
    IsDegree ((pullback f).obj L) d ↔ IsDegree L d := by
  refine ⟨fun h => ?_, isDegree_pull_of_iso f hL⟩
  let e := (pullbackComp (inv f) f).app L ≪≫
    (pullbackCongr (IsIso.inv_hom_id f)).app L ≪≫ (pullbackId Y).app L
  exact (Comparison.isDegree_iso e d).mp
    (isDegree_pull_of_iso (inv f) (Comparison.isLine_pull f L hL) h)

/-- The degree obtained by testing a line bundle on a closed integral curve depends only on
its image, as in `NumericalFacts.curves`. -/
public theorem curves {X : Scheme.{0}} (L : X.Modules) (hL : IsLine L) (a b : Curve X)
    (h : Set.range a.i = Set.range b.i) : numClass L a = numClass L b := by
  have := a.integral
  have := b.integral
  have := a.closed
  have := b.closed
  obtain ⟨e, _, he⟩ := presentation_iso (i := a.i) (j := b.i) h
  have h' : degree ((pullback e).obj ((pullback b.i).obj L)) =
      degree ((pullback b.i).obj L) :=
    congrArg Classical.epsilon (funext fun d =>
      propext (isDegree_pull_iso e (Comparison.isLine_pull b.i L hL) d))
  unfold numClass
  rw [← Comparison.degree_iso ((pullbackComp e b.i).app L ≪≫ (pullbackCongr he).app L)]
  exact congrArg Int.cast h'

end AbcDConjecture.Vojta.Geometry
