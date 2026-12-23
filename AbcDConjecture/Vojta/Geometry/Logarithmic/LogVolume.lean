/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.VB
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
public import AbcDConjecture.Vojta.Geometry.Logarithmic.DeterminantLine
public import AbcDConjecture.Vojta.Geometry.Logarithmic.JacobianScalar
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LogCotangent
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Volume
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sets.Closeds
import AbcDConjecture.Vojta.Geometry.Logarithmic.Cotangent
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.Monomial
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Logarithmic volumes on SNC pairs

The determinant of the inclusion of ordinary differentials is a section cutting out the reduced
boundary. The logarithmic Jacobian compares logarithmic volumes under pullback.
-/

@[expose] public noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)

namespace AbcDConjecture.Vojta.Geometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {n : ℕ} {K : Type} [Field K]

/-- An SNC pair whose structural map is smooth of relative dimension `n`. -/
structure SNCN (f : X ⟶ Spec (.of K)) (D : Set X) (n : ℕ) : Prop where
  snc : SNC f D
  dim : SmoothN f n

namespace SNCN

open logCotangent

variable {f : X ⟶ Spec (.of K)} {D : Set X}

lemma logCot (h : SNCN f D n) : (logCotangent f D).VBOfRank n :=
  vb h.snc h.dim.rdim

/-- The determinant scalar of a tuple of ordinary derivatives in the log cotangent bundle. -/
def volume (h : SNCN f D n) (x : X) (z : Fin n → X.presheaf.stalk x) : X.presheaf.stalk x :=
  h.logCot.volume x (dx f D x ∘ z)

/-- The Jacobian section of the inclusion of ordinary into logarithmic differentials. -/
def sectionIncl (h : SNCN f D n) : X.Raw :=
  (inclusion f D).jacobian h.dim.cot h.logCot

variable (h : SNCN f D n)

lemma volume_incl (x : X) (z : Fin n → X.presheaf.stalk x) :
    h.volume x z = h.sectionIncl x * h.dim.volume x z := by
  refine Eq.trans ?_ (((inclusion f D).volume_comp h.dim.cot h.logCot x
    (cotangent.dx f x ∘ z)).trans (congrArg (h.sectionIncl x * ·)
      (DFunLike.congr_fun (id_stalkMapAt x) (h.dim.volume x z))))
  exact congrArg (h.logCot.volume x) (funext fun i => (inclusion_dx f D x (z i)).symm)

lemma volume_dlog (x : X) (m : Fin n → MonoidAt D x) :
    h.volume x (α D x ∘ m) =
      (∏ i, α D x (m i)) * h.logCot.volume x (dlog f D x ∘ m) :=
  (congrArg (h.logCot.volume x) (funext fun i => dx_α f D (m i))).trans
    ((h.logCot.volume x).map_smul_univ (α D x ∘ m) (dlog f D x ∘ m))

lemma volume_chart {x : X} {z : Fin n → X.presheaf.stalk x} (c : IsLogChart f D x z) :
    Associated (boundarySection D x) (h.volume x z) := by
  refine (c.associated h.snc.nc.isCartier).trans ?_
  obtain ⟨m, _, e⟩ := c.freeGenerators h.snc.nc
  obtain rfl : z = α D x ∘ m := (funext e).symm
  obtain ⟨b, hb⟩ := exists_basis h.snc.nc m c
  rw [h.volume_dlog]
  exact associated_mul_unit_right _ _ ((h.logCot.isUnit_volume_iff _).mpr ⟨b, funext hb⟩)

lemma associated_sectionIncl (x : X) : Associated (boundarySection D x) (h.sectionIncl x) := by
  obtain ⟨z, c⟩ := h.snc.exists_logChart x (h.dim.rdim x)
  refine (h.volume_chart c).trans ?_
  rw [h.volume_incl]
  exact (associated_mul_unit_right _ _ (h.dim.volume_chart c.chart)).symm

lemma associated_volume (x : X) (z : Fin n → X.presheaf.stalk x) :
    Associated (boundarySection D x * h.dim.volume x z) (h.volume x z) := by
  rw [h.volume_incl]
  exact (h.associated_sectionIncl x).mul_right _

/-- The determinant of the inclusion of ordinary differentials cuts out the reduced boundary. -/
lemma cuts : Cuts (vanishingIdeal (Closeds.closure D))
    ((logCotangent f D).detLine / canonical f) h.sectionIncl where
  reg := by
    have hr := (inclusion f D).reg_jacobian h.dim.cot h.logCot
    rw [id_lineMap] at hr
    exact hr
  stalk x := by
    rw [(cuts_boundary h.snc.nc.isCartier).stalk, le_antisymm_iff,
      Ideal.span_singleton_le_span_singleton, Ideal.span_singleton_le_span_singleton]
    exact (h.associated_sectionIncl x).symm.dvd_dvd

variable {g : Y ⟶ Spec (.of K)} {E : Set Y}

lemma volume_pull (k : SNCN g E n) (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.presheaf.stalk (p y)) :
    k.volume y ((p.stalkMap y).hom ∘ z) = (mapOver w s).jacobian h.logCot k.logCot y *
      (p.stalkMap y).hom (h.volume (p y) z) := by
  rw [volume, volume, ← (mapOver w s).volume_comp]
  exact congrArg (k.logCot.volume y) (funext fun i => (mapOver_dx w s y (z i)).symm)

lemma boundary_dvd (h : SNCN f D n) (k : SNCN g E n)
    (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.presheaf.stalk (p y)) :
    (p.stalkMap y).hom (boundarySection D (p y)) ∣
      boundarySection E y * k.dim.volume y ((p.stalkMap y).hom ∘ z) := by
  refine dvd_trans ?_ (k.associated_volume _ _).symm.dvd
  rw [h.volume_pull k w s]
  exact dvd_mul_of_dvd_right (map_dvd _ (dvd_trans (dvd_mul_right _ _)
    (h.associated_volume _ _).dvd)) _

end SNCN

end AbcDConjecture.Vojta.Geometry
