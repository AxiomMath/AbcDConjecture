/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
public import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions
public import Mathlib.Algebra.GroupWithZero.Regular
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.Defs
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Transcendence.Geo.Ideal.Multiplicity
import AbcDConjecture.Transcendence.Geo.ModSh.Defs
import AbcDConjecture.Transcendence.Geo.ModSh.Pi
import AbcDConjecture.Transcendence.Geo.ModSh.Push
import AbcDConjecture.Transcendence.Geo.ModSh.PushTop
import AbcDConjecture.Transcendence.Geo.Proj.LinePull
import AbcDConjecture.Transcendence.Geo.Proj.Twist
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Transcendence.Geo.QC.Defs
import AbcDConjecture.Transcendence.Geo.QC.Push
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.RingTheory.Ideal.Span

/-!
# Restriction inequalities for dimensions of sections

Restriction to a closed subscheme is surjective on stalks. For an effective Cartier cut,
its kernel is the ambient line bundle twisted by the inverse of the cutting line. The
short exact sequence bounds the loss of global sections under that twist. Restriction
also gives additivity over complementary open-and-closed pieces.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry CategoryTheory Function
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap map𝒪 stalk_ker mem_support_ker)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
  (stalk mem_support_iff_stalk_ne_top exists_ideal_line)
open AbcDConjecture.Transcendence ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}}
variable (π : X ⟶ Sp k) {B : Line X}

section Restrict

variable (j : Y ⟶ X) (L : Line X)

/-- The restricted line bundle pushed forward to the ambient scheme. -/
private abbrev resMod := (map𝒪 j).pushMod (lineMap j L).toMod

private abbrev resMap : L.toMod.Hom (resMod j L) :=
  ((map𝒪 j).mapLine L).transpose

private abbrev counit := (map𝒪 j).counitMod (lineMap j L).toMod

private theorem counit_resMap (y : Y) (a : X.presheaf.stalk (j y)) :
    counit j L y (resMap j L (j y) a) = (j.stalkMap y).hom a :=
  ((map𝒪 j).mapLine L).counitMod_transpose y a

variable [IsClosedImmersion j]

private theorem counit_bij (y : Y) : Bijective (counit j L y) :=
  ((map𝒪 j).isPush_counitMod (lineMap j L).toMod).bijective_of_isInducing
    j.isClosedEmbedding.isInducing y

private theorem resMod_subsingleton {x : X} (hx : x ∉ Set.range j) :
    Subsingleton (resMod j L x) :=
  ((ModSh.Map.isPush_iff_isClosedEmbedding j.isClosedEmbedding).mp
    ((map𝒪 j).isPush_counitMod (lineMap j L).toMod)).2 x hx

private theorem resMap_surj (x : X) : Surjective (resMap j L x) := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    intro b
    obtain ⟨a, ha⟩ := SurjectiveOnStalks.stalkMap_surjective j y (counit j L y b)
    exact ⟨a, (counit_bij j L y).1 ((counit_resMap j L y a).trans ha)⟩
  · have := resMod_subsingleton j L hx
    exact fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

private theorem resMap_eq_zero (x : X) (a : X.presheaf.stalk x) :
    resMap j L x a = 0 ↔ a ∈ stalk j.ker x := by
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    rw [← (counit_bij j L y).1.eq_iff, counit_resMap, map_zero, stalk_ker]
    rfl
  · have := resMod_subsingleton j L hx
    have htop : stalk j.ker x = ⊤ := not_ne_iff.mp
      (mt (mem_support_iff_stalk_ne_top j.ker).mpr (mt (mem_support_ker j x).mp hx))
    rw [htop]
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩

private theorem resMap_bij [IsOpenImmersion j] {x : X} (hx : x ∈ Set.range j) :
    Bijective (resMap j L x) := by
  obtain ⟨y, rfl⟩ := hx
  apply ((counit_bij j L y).of_comp_iff' _).mp
  rw [show counit j L y ∘ resMap j L (j y) = (j.stalkMap y).hom from
    funext (counit_resMap j L y)]
  exact ConcreteCategory.bijective_of_isIso (j.stalkMap y)

private theorem resMod_fp [IsLocallyNoetherian X] : (resMod j L).FP :=
  (lineMap j L).fp.pushMod j

end Restrict

/-- Section dimensions add over two complementary open-and-closed subschemes. -/
public theorem hd_split [IsProjective π] {Z : Scheme.{0}}
    (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i]
    (hc : Set.range i = (Set.range j)ᶜ) (L : Line X) :
    hd π L = hd (j ≫ π) (lineMap j L) + hd (i ≫ π) (lineMap i L) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [hd, hd, hd, ← h0_push π, ← h0_push π, ← h0_prod π (resMod_fp j L) (resMod_fp i L)]
  apply h0_congr π ((resMap j L).prod (resMap i L))
  intro x
  by_cases hx : x ∈ Set.range j
  · have h := resMap_bij j L hx
    have := resMod_subsingleton i L (x := x) (by rw [hc]; exact not_not_intro hx)
    refine ⟨fun _ _ e ↦ h.1 (congrArg Prod.fst e), fun b ↦ ?_⟩
    obtain ⟨a, ha⟩ := h.2 b.1
    exact ⟨a, Prod.ext ha (Subsingleton.elim _ _)⟩
  · have h := resMap_bij i L (x := x) (by rw [hc]; exact hx)
    have := resMod_subsingleton j L hx
    refine ⟨fun _ _ e ↦ h.1 (congrArg Prod.snd e), fun b ↦ ?_⟩
    obtain ⟨a, ha⟩ := h.2 b.2
    exact ⟨a, Prod.ext (Subsingleton.elim _ _) ha⟩

variable {j : Y ⟶ X} {s : Raw X}

/-- An effective Cartier divisor cut out by a section, with `[IsClosedImmersion j]`
supplied separately. -/
public structure Cut (j : Y ⟶ X) (B : Line X) (s : Raw X) : Prop extends Cuts j.ker B s where
  regular : ∀ x, IsRegular (s x)

/-- A regular section that is a non-zero-divisor at each stalk defines an effective Cartier cut. -/
public theorem exists_cut (hs : B.Reg s) (hg : ∀ x, IsRegular (s x)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Cut i B s := by
  obtain ⟨I, hI⟩ := exists_ideal_line hs
  exact ⟨_, I.subschemeι, inferInstance, ⟨⟨hs, by rwa [I.ker_subschemeι]⟩, hg⟩⟩

/-- A nonzero regular section on an integral scheme defines an effective Cartier cut. -/
public theorem exists_cut_of_ne [IsIntegral X] (hs : B.Reg s) (h : s ≠ 0) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ Cut i B s :=
  exists_cut hs fun x ↦ isRegular_iff_ne_zero.mpr ((reg_ne_zero_iff hs x).mp h)

namespace Cut

variable [IsClosedImmersion j] (hc : Cut j B s)
include hc

/-- The cutting section is a unit precisely off the image of the cut. -/
public theorem unit_iff (x : X) : IsUnit (s x) ↔ x ∉ Set.range j := by
  rw [← mem_support_ker j x]
  exact hc.toCuts.isUnit_iff

private theorem ses (L : Line X) :
    ∃ u : (L / B).toMod.Hom L.toMod, ShortExact u (resMap j L) := by
  have hr : ((L / B)⁻¹ * L).Reg s := by
    rw [inv_div, div_mul_cancel]
    exact hc.reg
  refine ⟨homOfLine s (fun x _ ↦ hr x), ?_, ?_, resMap_surj j L⟩
  · exact fun x ↦ (hc.regular x).right
  · intro x a
    rw [resMap_eq_zero, hc.stalk, Ideal.mem_span_singleton']
    rfl

/-- The drop in section dimension under the inverse cutting twist is bounded by the
section dimension on the cut, with equality when the twisted bundle is acyclic. -/
public theorem restriction [IsProjective π] (L : Line X) :
    0 ≤ hd π L - hd π (L / B) ∧
      hd π L - hd π (L / B) ≤ hd (j ≫ π) (lineMap j L) ∧
      ((L / B).toMod.Acyclic → hd π L - hd π (L / B) = hd (j ≫ π) (lineMap j L)) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨_, h⟩ := hc.ses L
  rw [hd, hd, hd, ← h0_push]
  exact h0_shortExact π h L.fp (resMod_fp j L)

end Cut

/-- Twisting by an effective line bundle on an integral projective scheme does not
lower the section dimension. -/
public theorem hd_le_mul [IsIntegral X] [IsProjective π] (h : Eff B) (L : Line X) :
    hd π L ≤ hd π (L * B) := by
  obtain ⟨s, hs, x, hx⟩ := h
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs (fun e ↦ hx.ne_zero (congrFun e x))
  simpa only [mul_div_cancel_right, sub_nonneg] using (hc.restriction π (L * B)).1

end AbcDConjecture.Vojta.Geometry.Numerical
