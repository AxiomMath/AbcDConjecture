/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-!
# Generic evaluation of raw sections

Rational sections are functions at the generic point with specified lifts along the canonical maps
from the stalks.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Vojta.Geometry

namespace AbcDConjecture.AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- Evaluate a raw section in its generic stalk. -/
def atGen (X : Scheme.{0}) [IsIntegral X] : Raw X →+* X.functionField :=
  Pi.evalRingHom (fun x : X ↦ X.presheaf.stalk x) (genericPoint X)

/-- Generic evaluation is the value of the raw section at the generic point. -/
lemma atGen_apply (X : Scheme.{0}) [IsIntegral X] (s : Raw X) :
    atGen X s = s (genericPoint X) := rfl

/-- A local ring embeds into the function field. -/
lemma toFn_injective (X : Scheme.{0}) [IsIntegral X] (x : X) :
    Function.Injective (algebraMap (X.presheaf.stalk x) X.functionField) :=
  IsFractionRing.injective (X.presheaf.stalk x) X.functionField

/-- The map from the generic stalk to the function field is the identity. -/
lemma toFn_genericPoint (X : Scheme.{0}) [IsIntegral X] (a : X.functionField) :
    @algebraMap _ _ _ _ (stalkFunctionFieldAlgebra X (genericPoint X)) a = a := by
  change (X.presheaf.stalkSpecializes (specializes_refl (genericPoint X))).hom a = a
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- The image of a regular germ in the function field is its generic value. -/
lemma RegAt.toFn {x : X} {s : Raw X} (h : RegAt X x s) :
    algebraMap (X.presheaf.stalk x) X.functionField (s x) = atGen X s := by
  obtain ⟨U, hx, a, ha⟩ := h
  have hg : genericPoint X ∈ U := (genericPoint_specializes x).mem_open U.isOpen hx
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [ha x hx, X.algebraMap_germ_eq_germToFunctionField hx, atGen_apply, ha _ hg]

/-- Evaluating the pullback of a raw section commutes with the induced map of function fields. -/
lemma Hom.atGen_rawMap (f : X ⟶ Y) [IsDominant f] (s : Raw Y) :
    atGen X (rawMap f s) = mapFn f (atGen Y s) := by
  have h : f (genericPoint X) = genericPoint Y := genericPoint_map f
  have hs : algebraMap (Y.presheaf.stalk (f (genericPoint X))) Y.functionField
      (s (f (genericPoint X))) = atGen Y s := by
    generalize f (genericPoint X) = y at h ⊢
    subst y
    rw [atGen_apply]
    exact toFn_genericPoint Y (s (genericPoint Y))
  have hm := mapFn_toFn f (genericPoint X) (s (f (genericPoint X)))
  rw [hs, toFn_genericPoint] at hm
  exact hm.symm

end AbcDConjecture.AlgebraicGeometry.Scheme
