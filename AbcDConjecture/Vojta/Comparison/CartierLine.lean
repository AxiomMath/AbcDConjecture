/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Representation
public import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Frames
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary

/-! # The framed line of an effective Cartier divisor

The distinguished section cutting out the ideal in the framed realization lifts to a global
section of its sheaf of modules. Its germ is a non-zero-divisor in every chosen stalk frame.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData (IsCartier)

namespace AbcDConjecture.Vojta.Comparison

variable {X Y : Scheme.{0}} {L : Line X} {M N : X.Modules}

open Geometry (cartierLine cartierSection)
open Geometry.Bridge (sheaf)

/-- The stalkwise Cartier condition agrees with the formulation using affine neighborhoods. -/
public lemma effectiveCartier_iff (D : X.IdealSheafData) : IsEffectiveCartier D ↔ IsCartier D :=
  AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData.isCartier_iff.symm

/-- The framed Cartier line, realized as a sheaf of modules, has a section cutting out its
ideal in exactly the sense of `Vojta.LineOf`. -/
public theorem lineOf_cartier (D : X.IdealSheafData) (h : IsEffectiveCartier D) :
    LineOf D (sheaf (cartierLine D)) := by
  have hd := (effectiveCartier_iff D).mp h
  have cut := Geometry.cuts_cartier hd
  let e := Iso.refl (sheaf (cartierLine D))
  obtain ⟨s, hs⟩ := lift_global e cut.reg
  refine ⟨(represents_sheaf _).line, s, fun x => ⟨coord e x, ?_⟩⟩
  dsimp only
  rw [(raw_coord e s x trivial).trans (congrFun hs x)]
  exact ⟨cut.stalk x, cut.regular hd x⟩

private lemma cuts_of_lineOf {D : X.IdealSheafData} (h : LineOf D M) :
    ∃ (K : Line X) (s : AbcDConjecture.AlgebraicGeometry.Scheme.Raw X),
      Represents K M ∧ Geometry.Cuts D K s ∧ ∀ x, s x ∈ nonZeroDivisors (X.presheaf.stalk x) := by
  obtain ⟨hm, s, hs⟩ := h
  choose b hb using hs
  obtain ⟨N, r⟩ := isLine_iff_exists_representation.mp hm
  obtain ⟨K, e, he⟩ := r.present_coords b
  refine ⟨K, raw e s, ⟨e⟩, ⟨raw_reg e s, fun x => ?_⟩, fun x => ?_⟩
  · rw [← raw_coord e s x trivial, he]
    exact (hb x).1
  · rw [← raw_coord e s x trivial, he]
    exact (hb x).2

/-- A `LineOf` witness already implies that the ideal is effective Cartier. -/
public theorem effectiveCartier_of_lineOf {D : X.IdealSheafData} (h : LineOf D M) :
    IsEffectiveCartier D := by
  obtain ⟨_, _, _, cut, hreg⟩ := cuts_of_lineOf h
  exact (effectiveCartier_iff D).mpr (cut.isCartier hreg)

/-- For an effective Cartier ideal, the sheaves cut out by the ideal are precisely the
presentations of its framed Cartier line. -/
public lemma lineOf_iff {D : X.IdealSheafData} (h : IsEffectiveCartier D) :
    LineOf D M ↔ Represents (cartierLine D) M := by
  have hd := (effectiveCartier_iff D).mp h
  constructor
  · intro hM
    obtain ⟨_, _, r, hc, _⟩ := cuts_of_lineOf hM
    exact r.congr (hc.isomorphic (Geometry.cuts_cartier hd) hd)
  · rintro ⟨e⟩
    exact (lineOf_iso e).mpr (lineOf_cartier D h)

/-- Two sheaves with sections cutting out the same effective divisor are isomorphic. -/
public theorem lineOf_unique {D : X.IdealSheafData} (hM : LineOf D M) (hN : LineOf D N) :
    Nonempty (M ≅ N) := by
  have h := effectiveCartier_of_lineOf hM
  obtain ⟨i⟩ := (lineOf_iff h).mp hM
  obtain ⟨j⟩ := (lineOf_iff h).mp hN
  exact ⟨i ≪≫ j.symm⟩

/-- Flat pullback preserves the cutting section condition for the pulled-back ideal. -/
public theorem lineOf_pull {D : X.IdealSheafData} (f : Y ⟶ X) [Flat f] (hM : LineOf D M) :
    LineOf (D.comap f) ((Scheme.Modules.pullback f).obj M) := by
  have h := effectiveCartier_of_lineOf hM
  have hc := (effectiveCartier_iff D).mp h
  have hc' := hc.comap f
  apply (lineOf_iff ((effectiveCartier_iff _).mpr hc')).mpr
  exact (((lineOf_iff h).mp hM).pull f).congr (Geometry.cartierLine_comap f hc hc').symm

/-- An effective Cartier divisor determines a line sheaf, unique up to isomorphism, with the
properties in `Vojta.LineFacts`. -/
public theorem lineFacts (X : Scheme.{0}) : LineFacts X where
  coords := isLine_coords
  frame := isLine_frame
  iso := isLine_iso
  pull := isLine_pull
  tensor_line := isLine_tensor
  powers := isLine_powers
  divisor D h := ⟨sheaf (cartierLine D), fun _ => (lineOf_iff h).trans
    ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩⟩
  ideal := line_ideal

end AbcDConjecture.Vojta.Comparison
