/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
public import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Connected.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Comparisons of canonical bundles

Constant relative dimension lets us compare the top exterior powers of the
cotangent modules. The corresponding formulas for the log canonical line also
use comparison of the reduced boundary ideals.
-/

@[expose] public noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
  (EtaleAt lineMap rdim isLocallyConstant_rdim rdim_of_etale rdim_comp rdim_baseChange)

namespace AbcDConjecture.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

/-- The relative dimension function has one value on the entire source. -/
def ConstRdim (f : X ⟶ S) : Prop := ∃ n, ∀ x, rdim f x = n

/-- Canonical bundle comparison formulas and the comparison section for log canonical lines. -/
structure CanonicalSpec : Prop where
  /-- The canonical bundle commutes with arbitrary base change of a smooth morphism. -/
  canonical_baseChange {X Y S T : Scheme.{0}} {p : Y ⟶ X} {q : T ⟶ S}
      {f : X ⟶ S} {g : Y ⟶ T} [Smooth f] :
    IsPullback p g f q → ConstRdim f →
      (canonical g).Isomorphic (lineMap p (canonical f))
  /-- Étale precomposition pulls back the canonical bundle. -/
  canonical_precomp {X Y S : Scheme.{0}} (p : Y ⟶ X) [Etale p]
      {f : X ⟶ S} [Smooth f] :
    ConstRdim f → (canonical (p ≫ f)).Isomorphic (lineMap p (canonical f))
  /-- The relative canonical bundle of a composite is the product of the two factors. -/
  canonical_comp {X S T : Scheme.{0}} {f : X ⟶ S} {g : S ⟶ T}
      [Smooth f] [Smooth g] :
    ConstRdim f → ConstRdim g →
      (canonical (f ≫ g)).Isomorphic (canonical f * lineMap f (canonical g))
  /-- An étale morphism has trivial relative canonical line. -/
  canonical_etale {X S : Scheme.{0}} (f : X ⟶ S) [Etale f] :
    (canonical f).Isomorphic 1
  /-- The comparison section is invertible wherever `p` is étale. -/
  discrepancy {k : Type} [Field k] {X Y : Scheme.{0}} (p : Y ⟶ X)
      {f : X ⟶ Spec (.of k)} [Smooth f] {D : Set X} :
    NC f D → SNC (p ≫ f) (p ⁻¹' D) →
    ConstRdim f → ConstRdim (p ≫ f) →
    ∃ s : Raw Y,
      (logCanonical (p ≫ f) (p ⁻¹' D) / lineMap p (logCanonical f D)).Reg s ∧
      ∀ y, EtaleAt p y → IsUnit (s y)

lemma constRdim (f : X ⟶ S) [Smooth f] [PreconnectedSpace X] : ConstRdim f :=
  have ⟨_, e⟩ := (isLocallyConstant_rdim f).exists_eq_const
  ⟨_, congrFun e⟩

variable {f : X ⟶ S} [Smooth f]

lemma ConstRdim.baseChange {g : Y ⟶ T} {p : Y ⟶ X} {q : T ⟶ S}
    (sq : IsPullback p g f q) (h : ConstRdim f) : ConstRdim g :=
  have ⟨_, e⟩ := h
  ⟨_, fun y => (rdim_baseChange sq y).trans (e _)⟩

lemma ConstRdim.comp {g : S ⟶ T} [Smooth g]
    (h : ConstRdim f) (h' : ConstRdim g) : ConstRdim (f ≫ g) :=
  have ⟨_, e⟩ := h
  have ⟨_, e'⟩ := h'
  ⟨_, fun x => (rdim_comp f g x).trans (congrArg₂ _ (e _) (e' _))⟩

namespace CanonicalSpec

variable (spec : CanonicalSpec)
include spec

variable {D : Set X}

lemma logCanonical_baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    [IsReduced S] [IsReduced T]
    (sq : IsPullback p g f q) (h : NC f D) (hr : ConstRdim f) :
    (logCanonical g (p ⁻¹' D)).Isomorphic (lineMap p (logCanonical f D)) := by
  unfold logCanonical
  rw [map_mul]
  exact (spec.canonical_baseChange sq hr).mul (h.boundaryLine_baseChange sq)

lemma logCanonical_precomp (p : Y ⟶ X) [Etale p] [IsReduced S]
    (h : NC f D) (hr : ConstRdim f) :
    (logCanonical (p ≫ f) (p ⁻¹' D)).Isomorphic (lineMap p (logCanonical f D)) := by
  unfold logCanonical
  rw [map_mul]
  exact (spec.canonical_precomp p hr).mul (boundaryLine_comap p h.isCartier)

end CanonicalSpec

end AbcDConjecture.Vojta.Geometry
