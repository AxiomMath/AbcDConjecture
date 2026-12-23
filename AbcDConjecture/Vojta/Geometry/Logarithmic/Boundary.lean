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
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Sets.Closeds
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Set.Image
import Mathlib.RingTheory.Ideal.Operations

/-!
# Sections cutting out a boundary

`Cuts I L s` means that the regular section `s` of the framed line `L` cuts out `I` stalkwise.
Cutting sections are preserved by pullback and multiply to cut out products. The reduced boundary
has the vanishing ideal of its closure.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Geometry

open AbcDConjecture CategoryTheory
open _root_.AlgebraicGeometry (Scheme)
open _root_.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw 𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap rawMap_apply)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
open AbcDConjecture.Transcendence (LineBundle)
open TopologicalSpace (Closeds)
open scoped nonZeroDivisors

variable {X Y : Scheme.{0}}

/-- A regular section of a framed line that generates an ideal at every stalk. -/
structure Cuts (I : X.IdealSheafData) (L : Line X) (s : Raw X) : Prop where
  reg : L.Reg s
  stalk : ∀ x, stalk I x = Ideal.span {s x}

variable {I J : X.IdealSheafData} {L M : Line X} {s t : Raw X}

/-- The line and section chosen for an effective Cartier ideal do cut it out. -/
lemma cuts_cartier (h : IsCartier I) :
    Cuts I (cartierLine I) (cartierSection I) := by
  obtain ⟨L, s, hL⟩ := h.exists_line
  obtain ⟨a, b⟩ : (cartierLine I).Reg (cartierSection I) ∧
      ∀ x, I.stalk x = Ideal.span {cartierSection I x} :=
    Classical.epsilon_spec (p := fun p : Line X × Raw X =>
      p.1.Reg p.2 ∧ ∀ x, I.stalk x = Ideal.span {p.2 x}) ⟨(L, s), hL⟩
  exact ⟨a, b⟩

namespace Cuts

lemma isCartier (hs : Cuts I L s) (hr : ∀ x, s x ∈ (X.presheaf.stalk x)⁰) : IsCartier I :=
  isCartier_line hs.reg hr hs.stalk

lemma regular (hs : Cuts I L s) (h : IsCartier I) (x : X) :
    s x ∈ (X.presheaf.stalk x)⁰ :=
  (h.principal x).of_le_span (hs.stalk x).le

lemma isUnit_iff (hs : Cuts I L s) {x : X} :
    IsUnit (s x) ↔ x ∉ I.support := by
  rw [mem_support_iff_stalk_ne_top, hs.stalk, not_ne_iff, Ideal.span_singleton_eq_top]

lemma top : Cuts (X := X) ⊤ 1 1 where
  reg := LineBundle.regAt_one (𝒪 X)
  stalk := by simp

lemma comap (hs : Cuts I L s) (f : Y ⟶ X) :
    Cuts (I.comap f) (lineMap f L) (rawMap f s) where
  reg := hs.reg.pull f
  stalk y := by rw [stalk_comap, hs.stalk, Ideal.map_span, Set.image_singleton, rawMap_apply]

lemma mul (hs : Cuts I L s) (ht : Cuts J M t) :
    Cuts (I * J) (L * M) (s * t) where
  reg := hs.reg.mul ht.reg
  stalk x := by
    rw [stalk_mul, hs.stalk, ht.stalk, Ideal.span_singleton_mul_span_singleton]
    rfl

lemma pow (hs : Cuts I L s) (n : ℕ) :
    Cuts (I ^ n) (L ^ n) (s ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero]; exact top
  | succ n ih => rw [pow_succ, pow_succ, pow_succ]; exact ih.mul hs

lemma dvd_iff (hs : Cuts I L s) (ht : Cuts J M t) (x : X) :
    s x ∣ t x ↔ J.stalk x ≤ I.stalk x := by
  rw [hs.stalk, ht.stalk, Ideal.span_singleton_le_span_singleton]

lemma exists_quotient (hs : Cuts I L s) (ht : Cuts J M t) (h : IsCartier I)
    (hle : J ≤ I) :
    ∃ u : Raw X, (M / L).Reg u ∧ s * u = t ∧
      ∀ x, IsUnit (u x) ↔ J.stalk x = I.stalk x := by
  choose u hu using fun x => (hs.dvd_iff ht x).mpr (stalk_mono hle x)
  have he : s * u = t := funext fun x => (hu x).symm
  refine ⟨u, hs.reg.div (hs.regular h) ?_, he, ?_⟩
  · rw [he, mul_div_cancel]
    exact ht.reg
  · intro x
    rw [← (stalk_mono hle x).ge_iff_eq, hs.stalk, ht.stalk, hu x,
      span_le_mul_iff (hs.regular h x)]

lemma exists_iso (hs : Cuts I L s) (ht : Cuts I M t) (h : IsCartier I) :
    ∃ u : (Raw X)ˣ, (M / L).Reg u.val ∧ s * u.val = t := by
  obtain ⟨u, hr, he, hu⟩ := hs.exists_quotient ht h le_rfl
  exact ⟨(Pi.isUnit_iff.mpr (fun x => (hu x).mpr rfl)).unit, hr, he⟩

lemma isomorphic (hs : Cuts I L s) (ht : Cuts I M t) (h : IsCartier I) :
    L.Isomorphic M :=
  have ⟨u, hr, _⟩ := hs.exists_iso ht h
  ⟨u, by rw [← hr.eq_principal, div_mul_cancel]⟩

end Cuts

lemma cartierLine_top : (cartierLine (X := X) ⊤).Isomorphic 1 :=
  (cuts_cartier isCartier_top).isomorphic Cuts.top isCartier_top

lemma cartierLine_comap (f : Y ⟶ X) (h : IsCartier I) (h' : IsCartier (I.comap f)) :
    (cartierLine (I.comap f)).Isomorphic (lineMap f (cartierLine I)) :=
  (cuts_cartier h').isomorphic ((cuts_cartier h).comap f) h'

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : IsCartier (vanishingIdeal (Closeds.closure D))) :
    Cuts (vanishingIdeal (Closeds.closure D)) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

lemma le_boundaryIdeal_iff : I ≤ vanishingIdeal (Closeds.closure D) ↔ D ⊆ I.support := by
  rw [← le_support_iff_le_vanishingIdeal]
  exact I.support.isClosed.closure_subset_iff

lemma boundaryIdeal_of_isClosed (hD : IsClosed D) :
    vanishingIdeal (Closeds.closure D) = vanishingIdeal ⟨D, hD⟩ := by
  congr 1
  exact SetLike.coe_injective hD.closure_eq

lemma coe_support_boundaryIdeal (D : Set X) :
    ((vanishingIdeal (Closeds.closure D)).support : Set X) = closure D :=
  coe_support_vanishingIdeal _

lemma mem_support_boundaryIdeal (hD : IsClosed D) {x : X} :
    x ∈ (vanishingIdeal (Closeds.closure D)).support ↔ x ∈ D := by
  change x ∈ ((vanishingIdeal (Closeds.closure D)).support : Set X) ↔ _
  rw [coe_support_boundaryIdeal, hD.closure_eq]

lemma boundaryIdeal_empty : vanishingIdeal (Closeds.closure (∅ : Set X)) = ⊤ := by
  rw [boundaryIdeal_of_isClosed isClosed_empty]
  exact vanishingIdeal_bot

lemma boundaryLine_empty : (boundaryLine (X := X) ∅).Isomorphic 1 := by
  rw [boundaryLine, boundaryIdeal_empty]
  exact cartierLine_top

lemma boundaryLine_comap_of_eq (f : Y ⟶ X)
    (h : IsCartier (vanishingIdeal (Closeds.closure D)))
    (h' : IsCartier (vanishingIdeal (Closeds.closure E)))
    (e : vanishingIdeal (Closeds.closure E) = (vanishingIdeal (Closeds.closure D)).comap f) :
    (boundaryLine E).Isomorphic (lineMap f (boundaryLine D)) := by
  rw [boundaryLine, e]
  exact cartierLine_comap f h (e ▸ h')

end AbcDConjecture.Vojta.Geometry
