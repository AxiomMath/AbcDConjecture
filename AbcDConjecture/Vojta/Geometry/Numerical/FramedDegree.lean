/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
public import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Iso

/-!
# Degrees of framed lines

Coordinates in stalk frames preserve zero counts. The sheaf degree is the difference of zero counts
of regular raw sections, and numerical classes are compared on each test curve.
-/

public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Bridge

variable {X : Scheme.{0}}

/-- The coordinates of a global section have the same total zero multiplicity as the section. -/
theorem zeros_sections (L : Line X) (s : Γ(sheaf L, ⊤)) :
    zeros (Line.sections L s).val = Vojta.zeros (sheaf L) s :=
  zeros_eq_vojta_zeros_of_frames s (trivialization L) fun x => (Line.sections_apply L s x).symm

private theorem sections_ne_zero_iff (L : Line X) (s : Γ(sheaf L, ⊤)) :
    (Line.sections L s).val ≠ 0 ↔ s ≠ 0 := by
  have hzero : (Line.sections L 0).val = 0 := by
    funext x
    rw [Line.sections_apply, map_zero, map_zero]
    rfl
  rw [← hzero, ne_eq, ← Subtype.ext_iff, (Line.sections L).injective.eq_iff]

/-- The native degree relation is computed by a difference of zero counts in stalk frames. -/
theorem isDegree_iff_framed (L : Line X) (d : ℤ) :
    Vojta.IsDegree (sheaf L) d ↔
      ∃ (M : Line X) (s t : Raw X), (L * M).Reg s ∧ s ≠ 0 ∧ M.Reg t ∧ t ≠ 0 ∧
        d = (zeros s : ℤ) - zeros t := by
  constructor
  · rintro ⟨F, hF, s, t, hs, ht, hd⟩
    obtain ⟨M, ⟨e⟩⟩ := (Line.exists_iff F).mpr hF
    obtain ⟨m⟩ := Line.realize_tensor L M
    let f := (Comparison.tensorCongr (Iso.refl (sheaf L)) e).symm ≪≫ m.symm
    let a := Line.sections (L * M) (f.hom.app ⊤ s)
    let b := Line.sections M (e.inv.app ⊤ t)
    refine ⟨M, a.val, b.val, a.property, ?_, b.property, ?_, ?_⟩
    · exact (sections_ne_zero_iff _ _).mpr
        ((map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso (f.hom.app ⊤)).injective).mpr hs)
    · exact (sections_ne_zero_iff _ _).mpr
        ((map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).injective).mpr ht)
    · have hz : Vojta.zeros F t = Vojta.zeros (sheaf M) (e.inv.app ⊤ t) :=
        Comparison.zeros_iso e.symm t
      simpa only [a, b, zeros_sections, ← Comparison.zeros_iso f s, ← hz] using hd
  · rintro ⟨M, s, t, hs, hs0, ht, ht0, hd⟩
    obtain ⟨m⟩ := Line.realize_tensor L M
    let a := (Line.sections (L * M)).symm ⟨s, hs⟩
    let b := (Line.sections M).symm ⟨t, ht⟩
    have ha : (Line.sections (L * M) a).val = s :=
      congrArg Subtype.val ((Line.sections (L * M)).apply_symm_apply ⟨s, hs⟩)
    have hb : (Line.sections M b).val = t :=
      congrArg Subtype.val ((Line.sections M).apply_symm_apply ⟨t, ht⟩)
    refine ⟨sheaf M, (Line.exists_iff _).mp ⟨M, ⟨Iso.refl _⟩⟩, m.hom.app ⊤ a, b, ?_, ?_, ?_⟩
    · apply (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso (m.hom.app ⊤)).injective).mpr
      exact (sections_ne_zero_iff _ _).mp (ha ▸ hs0)
    · exact (sections_ne_zero_iff _ _).mp (hb ▸ ht0)
    · simpa only [← Comparison.zeros_iso m a, ← zeros_sections, ha, hb] using hd

/-- On each test curve the numerical class is the degree of the realized framed pullback. -/
theorem numClass_sheaf_apply (L : Line X) (c : Vojta.Curve X) :
    Vojta.numClass (sheaf L) c = (Vojta.degree (sheaf (lineMap c.i L)) : ℝ) := by
  obtain ⟨e⟩ := Line.realize_pull L c.i
  exact congrArg Int.cast (Comparison.degree_iso e)

end AbcDConjecture.Vojta.Geometry.Numerical
