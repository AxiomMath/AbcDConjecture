/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme

/-! # Equivalence of line bundle presentations

Invertibility of a module sheaf is equivalent to having a framed presentation. Tensoring,
pulling back, and taking powers admit presentations by the same operations on framed lines.
Taking the inverse framed line gives an actual inverse under the sheafified tensor product.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Comparison

open Geometry.Bridge (sheaf)

variable {X Y : Scheme.{0}} {L K : Line X} {M N : X.Modules}

/-- The framed presentation covers precisely the locally free sheaves of rank one. -/
public lemma isLine_iff_exists_representation : IsLine M ↔ ∃ L, Represents L M :=
  (Geometry.Line.exists_iff M).symm.trans
    (exists_congr fun _ => ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩)

/-- A sheaf presented by a framed line is invertible. -/
public lemma Represents.line (h : Represents L M) : IsLine M :=
  isLine_iff_exists_representation.mpr ⟨L, h⟩

/-- Isomorphic lines present the same sheaf. -/
public lemma Represents.congr (h : Represents L M) (e : L.Isomorphic K) : Represents K M := by
  obtain ⟨j⟩ := h
  obtain ⟨i⟩ := Geometry.Line.isomorphic_iff.mp e
  exact ⟨j ≪≫ i⟩

/-- Two presentations of a single sheaf are isomorphic as framed lines. -/
public lemma Represents.isomorphic (h : Represents L M) (h' : Represents K M) : L.Isomorphic K := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  exact Geometry.Line.isomorphic_iff.mpr ⟨i.symm ≪≫ j⟩

/-- The framed pullback presents the sheaf pullback. -/
public lemma Represents.pull (h : Represents L M) (f : Y ⟶ X) :
    Represents (lineMap f L) ((Scheme.Modules.pullback f).obj M) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := Geometry.Line.realize_pull L f
  exact ⟨(Scheme.Modules.pullback f).mapIso i ≪≫ j⟩

/-- The product of framed lines presents the tensor product of module sheaves. -/
public lemma Represents.mul (h : Represents L M) (h' : Represents K N) :
    Represents (L * K) (tensor M N) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  obtain ⟨u⟩ := Geometry.Line.realize_tensor L K
  exact ⟨tensorCongr i j ≪≫ u.symm⟩

/-- Framed powers present iterated tensor powers of module sheaves. -/
public lemma Represents.pow (h : Represents L M) (n : ℕ) : Represents (L ^ n) (tensorPow M n) := by
  unfold tensorPow
  induction n with
  | zero =>
    rw [pow_zero]
    exact represents_unit X
  | succ n ih =>
    erw [pow_succ, Function.iterate_succ_apply']
    exact ih.mul h

/-- The realization of the inverse framed line is an inverse to the presented sheaf. -/
public lemma Represents.tensor_inverse (h : Represents L M) :
    IsLine (sheaf L⁻¹) ∧ Nonempty (tensor M (sheaf L⁻¹) ≅ SheafOfModules.unit X.ringCatSheaf) := by
  have hi := represents_sheaf L⁻¹
  have hs := h.mul hi
  rw [mul_inv_cancel] at hs
  obtain ⟨f⟩ := hs
  obtain ⟨u⟩ := represents_unit X
  exact ⟨hi.line, ⟨f ≪≫ u.symm⟩⟩

/-- A nonzero regular raw section of the framed difference `K^n / L` produces precisely a
nonzero section of the sheaf tensor power twisted by an inverse to `M`. -/
public theorem Represents.nonzero_section_twist (h : Represents L M) (hK : Represents K N) (n : ℕ)
    {s : AbcDConjecture.AlgebraicGeometry.Scheme.Raw X} (hs : (K ^ n / L).Reg s) (hne : s ≠ 0) :
    ∃ Mi : X.Modules, IsLine Mi ∧ Nonempty (tensor M Mi ≅ SheafOfModules.unit X.ringCatSheaf) ∧
      ∃ t : Γ(tensor (tensorPow N n) Mi, ⊤), t ≠ 0 := by
  obtain ⟨i⟩ := (hK.pow n).mul (represents_sheaf L⁻¹)
  obtain ⟨t, e⟩ := lift_global i (by simpa only [div_eq_mul_inv] using hs)
  exact ⟨_, h.tensor_inverse.1, h.tensor_inverse.2, t, (raw_ne_zero i t).mp (e ▸ hne)⟩

end AbcDConjecture.Vojta.Comparison
