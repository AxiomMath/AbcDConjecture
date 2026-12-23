/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Blowup.AmpleUnit
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Resolution.OutputCore
public import AbcDConjecture.Transcendence.Geo.Resolution.Spec
public import AbcDConjecture.Transcendence.Geo.Smooth.SNCDefs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
import AbcDConjecture.Transcendence.Geo.Resolution.Horizontal
import AbcDConjecture.Transcendence.Geo.Resolution.HorizontalCore
import AbcDConjecture.Transcendence.Geo.Resolution.Vertical
import Mathlib.Data.Set.Image

/-!
# Embedded resolution output

The vertical construction gives a journey in the smooth ambient space. Horizontal steps add labels
for the prescribed divisors on the interior. A projective journey with these labels determines a
resolution model.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.Resolution

open _root_.CategoryTheory _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry (Sp IsQuasiProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (AmpleUnit)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (SNC)

variable {k : Type} [Field k] [CharZero k]
variable {U B : Scheme.{0}} {u : U ⟶ Sp k} {ι : Type} {D : ι → U.IdealSheafData}

/-- Read off a resolution with a chosen smooth ambient and interior chart. -/
theorem embedded {W : Scheme.{0}}
    (f : B ⟶ Sp k) [IsQuasiProjective f] [Smooth f]
    (a : W ⟶ B) [IsOpenImmersion a]
    (i : U ⟶ W) [IsClosedImmersion i]
    (eq : (i ≫ a) ≫ f = u) (snc : SNC u D) :
    ∃ (M : Model u) (p : M.Y ⟶ B), M.Resolves (i ≫ a) f p ∧ M.Extends D ∧
      (AmpleUnit (Set.range a) → AmpleUnit (Set.range M.j)) := by
  have snc' : SNC ((i ≫ a) ≫ f) D := eq.symm ▸ snc
  have : Smooth (i ≫ a ≫ f) := by simpa only [Category.assoc] using snc'.smooth
  obtain ⟨_, T, _, h⟩ := (vertical f a i).horizontal snc' Set.univ
  have := snc.finite
  exact T.exists_model eq (fun _ _ he => h.inj (Set.mem_univ _) (Set.mem_univ _) he)
    (fun j => h.label j (Set.mem_univ _)) h.complete

end AbcDConjecture.Transcendence.Resolution
