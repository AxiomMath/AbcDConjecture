/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Centers and local Weil heights
-/

public section

open CategoryTheory AlgebraicGeometry Filter Topology
open AbcDConjecture.Transcendence.Arith
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (pt Raw RegAt)

namespace AbcDConjecture.Vojta.Geometry

/-- Existence on proper schemes and a specialization criterion on separated schemes. -/
structure CenterSpec : Prop where
  exists_center {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π]
    {ι : Type} (u : Ultrafilter ι) {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, pt X (F i)) (v : ∀ i, Place (F i)) :
    ∃ c, IsCenter u x v c
  specializes {X : Scheme.{0}} [X.IsSeparated]
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)}
    {c d : X} (h : IsCenter u x v c)
    (hd : Tendsto (fun i => (x i).support) u (𝓝 d))
    (hb : ∀ {s : Raw X} (_ : RegAt X d s), ∃ C : PlaceBound,
      ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)) :
    c ⤳ d

/-- The specialization criterion forces any two centers on a separated scheme to agree. -/
lemma CenterSpec.unique (S : CenterSpec) {X : Scheme.{0}} [X.IsSeparated]
    {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)}
    {c d : X} (hc : IsCenter u x v c) (hd : IsCenter u x v d) : c = d :=
  ((S.specializes hc hd.support hd.upper).antisymm
    (S.specializes hd hc.support hc.upper)).eq

end AbcDConjecture.Vojta.Geometry
