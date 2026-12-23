/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LogVolume
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Volume
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sets.Closeds
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Decompose
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Logarithmic.SmoothDifferentials
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span

/-!
# The comparison section of log canonical lines

After pulling back to étale charts, divisibility follows from the logarithmic
volume formula for simple normal crossings. The pullback boundary equation is
regular, so it can be divided out of the product of the source boundary
section and the ordinary Jacobian. For exact inverse-image boundaries the
result is a unit at every point where the map is étale.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw exists_regAt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData

namespace AbcDConjecture.Vojta.Geometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {D : Set X} {E : Set Y}

lemma dvd_of_mapOs_dvd (p : Y ⟶ X) [Flat p] (y : Y) {a b : X.presheaf.stalk (p y)}
    (h : (p.stalkMap y).hom a ∣ (p.stalkMap y).hom b) : a ∣ b := by
  let := (p.stalkMap y).hom.toAlgebra
  have : Module.FaithfullyFlat (X.presheaf.stalk (p y)) (Y.presheaf.stalk y) :=
    faithfullyFlat_mapOs p y
  rw [← Ideal.mem_span_singleton,
    ← (Ideal.span {a}).comap_map_eq_self_of_faithfullyFlat (B := Y.presheaf.stalk y),
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact h

lemma boundarySection_comap (p : Y ⟶ X) [Smooth p]
    (hc : IsCartier (vanishingIdeal (Closeds.closure D))) (y : Y) :
    Associated (rawMap p (boundarySection D) y) (boundarySection (p ⁻¹' D) y) := by
  have h := (cuts_boundary hc).comap p
  rw [← boundaryIdeal_comap D p] at h
  have hc' := isCartier_boundaryIdeal_comap p hc
  obtain ⟨u, _, e⟩ := h.exists_iso (cuts_boundary hc') hc'
  rw [← e, Pi.mul_apply]
  exact associated_mul_unit_right _ _ (Pi.isUnit_iff.mp u.isUnit y)

variable {K : Type} [Field K] {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)} {n : ℕ}

/-- A normal crossings pair smooth over a field in relative dimension `n`. -/
structure NCN (f : X ⟶ Spec (.of K)) (D : Set X) (n : ℕ) : Prop where
  /-- The boundary has normal crossings. -/
  nc : NC f D
  /-- The structural morphism is smooth of relative dimension `n`. -/
  dim : SmoothN f n

namespace NCN

open CategoryTheory.Limits

lemma exists_split (h : NCN f D n) (k : NCN g E n) (p : Y ⟶ X) (y : Y) :
    ∃ (X' Y' : Scheme.{0}) (i : X' ⟶ X) (j : Y' ⟶ Y) (q : Y' ⟶ X'),
      Etale i ∧ Etale j ∧ j ≫ p = q ≫ i ∧ y ∈ Set.range j ∧
      SNCN (i ≫ f) (i ⁻¹' D) n ∧ SNCN (j ≫ g) (j ⁻¹' E) n := by
  obtain ⟨Y₁, b, _, ⟨y₁, rfl⟩, hy⟩ := k.nc y
  obtain ⟨X', i, _, ⟨x', e⟩, hx⟩ := h.nc ((b ≫ p) y₁)
  obtain ⟨y', _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x' y₁ e
  refine ⟨X', _, i, pullback.snd i (b ≫ p) ≫ b, pullback.fst i (b ≫ p), inferInstance,
    inferInstance, by rw [Category.assoc, pullback.condition], ⟨y', rfl⟩,
    ⟨hx, h.dim.precomp _⟩, ?_, k.dim.precomp _⟩
  rw [Category.assoc]
  exact hy.precomp (pullback.snd i (b ≫ p))

lemma volume_dvd (h : NCN f D n) (k : NCN g E n) (w : p ≫ f = g)
    (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (z : Fin n → Raw X) :
    rawMap p (boundarySection D) y ∣ boundarySection E y *
      k.dim.volume y (fun a => rawMap p (z a) y) := by
  obtain ⟨X', Y', i, j, q, _, _, e, ⟨u, rfl⟩, h', k'⟩ := h.exists_split k p y
  have w' : q ≫ i ≫ f = j ≫ g := by rw [← Category.assoc, ← e, Category.assoc, w]
  have s' : Set.MapsTo q (j ⁻¹' E)ᶜ (i ⁻¹' D)ᶜ := by
    intro v hv
    change (q ≫ i) v ∈ Dᶜ
    rw [← e]
    exact s (x := j v) hv
  have comm (t : Raw X) : (j.stalkMap u).hom (rawMap p t (j u)) =
      (q.stalkMap u).hom (rawMap i t (q u)) := by
    have eq : rawMap (j ≫ p) t u = rawMap (q ≫ i) t u := by rw [e]
    rw [comp_rawMap, comp_rawMap] at eq
    exact eq
  apply dvd_of_mapOs_dvd j u
  rw [comm, map_mul]
  refine dvd_trans ((boundarySection_comap i h.nc.isCartier _).map _).dvd ?_
  refine dvd_trans (h'.boundary_dvd k' w' s' _ (fun a => rawMap i (z a) (q u)))
    (mul_dvd_mul (boundarySection_comap j k.nc.isCartier u).symm.dvd ?_)
  refine dvd_trans ?_ (k.dim.volume_etale k'.dim rfl (etaleAt j u) _).symm.dvd
  exact dvd_of_eq (congrArg (k'.dim.volume u) (funext fun a => (comm (z a)).symm))

variable (h : NCN f D n) (k : NCN g E n)

lemma jacobian_dvd (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    rawMap p (boundarySection D) y ∣ boundarySection E y * h.dim.jacobian k.dim w y := by
  obtain ⟨z, c⟩ := h.dim.exists_chart (p y)
  choose t _ e using fun a => exists_regAt X (z a)
  obtain rfl : z = fun a => t a (p y) := (funext e).symm
  refine dvd_trans ?_ (associated_mul_unit_right _ _
    ((h.dim.volume_chart c).map (p.stalkMap y).hom)).symm.dvd
  rw [mul_assoc, ← h.dim.volume_pull k.dim w]
  exact h.volume_dvd k w s y t

open scoped nonZeroDivisors

include h k in
lemma regular_pull (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    rawMap p (boundarySection D) y ∈ (Y.presheaf.stalk y)⁰ := by
  have := k.dim.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have hc := (cuts_boundary h.nc.isCartier).comap p
  refine hc.regular (k.nc.isCartier.of_support_le ?_ (fun _ => ⟨_, hc.stalk _⟩)) y
  intro u hu
  rw [mem_support_comap, mem_support_boundaryIdeal h.nc.isClosed] at hu
  rw [mem_support_boundaryIdeal k.nc.isClosed]
  by_contra hn
  exact s hn hu

lemma exists_discrepancy (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ∃ t : Raw Y, (logCanonical g E / lineMap p (logCanonical f D)).Reg t ∧
      rawMap p (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w := by
  choose t e using h.jacobian_dvd k w s
  have eq : rawMap p (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w :=
    funext fun y => (e y).symm
  refine ⟨t, ((cuts_boundary h.nc.isCartier).comap p).reg.div (h.regular_pull k s) ?_, eq⟩
  rw [eq, logCanonical, logCanonical, map_mul, ← div_div, mul_div_cancel,
    mul_comm (canonical g), mul_div_assoc]
  exact (cuts_boundary k.nc.isCartier).reg.mul (h.dim.reg_jacobian k.dim w)

include h k in
lemma discrepancy (w : p ≫ f = g) (e : E = p ⁻¹' D) :
    ∃ t : Raw Y,
      (logCanonical g E / lineMap p (logCanonical f D)).Reg t ∧
      ∀ y, EtaleAt p y → IsUnit (t y) := by
  subst E
  obtain ⟨t, ht, eq⟩ := h.exists_discrepancy k w (fun _ h => h)
  refine ⟨t, ht, fun y hp => ?_⟩
  have hle : (vanishingIdeal (Closeds.closure D)).comap p ≤
      vanishingIdeal (Closeds.closure (p ⁻¹' D)) :=
    le_boundaryIdeal_iff.mpr fun y hy => (mem_support_comap _ _ _).mpr
      ((mem_support_boundaryIdeal h.nc.isClosed).mpr hy)
  have hc := cuts_boundary k.nc.isCartier
  obtain ⟨u, hu⟩ := (hc.dvd_iff ((cuts_boundary h.nc.isCartier).comap p) y).mpr (stalk_mono hle y)
  have e : u * t y = h.dim.jacobian k.dim w y :=
    (mul_cancel_left_mem_nonZeroDivisors (hc.regular k.nc.isCartier y)).mp (by
      rw [← mul_assoc, ← hu]
      exact congrFun eq y)
  exact (IsUnit.mul_iff.mp (e.symm ▸ h.dim.isUnit_jacobian k.dim w hp)).2

end NCN

lemma NC.discrepancy (p : Y ⟶ X) [Smooth f] [Smooth (p ≫ f)]
    (h : NC f D) (k : NC (p ≫ f) (p ⁻¹' D))
    (hf : ConstRdim f) (hg : ConstRdim (p ≫ f)) :
    ∃ t : Raw Y,
      (logCanonical (p ≫ f) (p ⁻¹' D) / lineMap p (logCanonical f D)).Reg t ∧
      ∀ y, EtaleAt p y → IsUnit (t y) := by
  by_cases he : ∃ y, EtaleAt p y
  · obtain ⟨y, hy⟩ := he
    obtain ⟨n, e⟩ := hf
    obtain ⟨m, d⟩ := hg
    have hn : SmoothN f n := ⟨inferInstance, e⟩
    obtain ⟨z, c⟩ := hn.exists_chart (p y)
    obtain rfl : m = n := (d y).symm.trans ((c.precomp hy).rdim.trans (by simp))
    exact NCN.discrepancy ⟨h, hn⟩ ⟨k, inferInstance, d⟩ rfl rfl
  · exact ⟨0, LineBundle.reg_zero _, fun y hp => (he ⟨y, hp⟩).elim⟩

/-- The canonical comparison formulas and discrepancy section hold for the framed lines. -/
theorem canonicalSpec : CanonicalSpec where
  canonical_baseChange := canonical_baseChange
  canonical_precomp p := canonical_precomp p
  canonical_comp := canonical_comp
  canonical_etale := canonical_etale
  discrepancy p := by
    intro f _ D h k
    have := k.smooth
    exact h.discrepancy p k.nc

end AbcDConjecture.Vojta.Geometry
