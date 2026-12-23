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
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Numerical.DegreeSpec
public import AbcDConjecture.Vojta.Geometry.Numerical.RestrictionInequalities
public import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions
public import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Proj.Twist
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Transcendence.Geo.QC.Cohom
import AbcDConjecture.Transcendence.PeriodRelations.Proper.SerreVanishing
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Vojta.Geometry.Numerical.CurveCutLengths
import AbcDConjecture.Vojta.Geometry.Numerical.FramedDegree
import AbcDConjecture.Vojta.Geometry.Numerical.PureDimension
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Degree and numerical classes of line bundles

Serre vanishing makes the restriction inequality an equality under high twists. On an
integral projective curve, the resulting difference of section dimensions computes the
native degree. This proves uniqueness and additivity and gives the numerical class laws
by applying the degree laws on every test curve.
-/

public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry _root_.CategoryTheory Filter
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap comp_lineMap id_lineMap)
open AbcDConjecture.Transcendence (LineBundle)
open Bridge (sheaf)

variable {k : Type} [Field k] {X Y : Scheme.{0}} {A B L : Line X}

private theorem acyclic_of_iso (e : A.Isomorphic B) (ha : A.toMod.Acyclic) :
    B.toMod.Acyclic := by
  obtain ⟨u, hu⟩ := e
  let g := LineBundle.equivOfPrincipal u hu
  intro i hi
  have := ha i hi
  exact (g.toHom.bijective_H (fun x => (g.stalk x).bijective) i).surjective.subsingleton

variable {π : X ⟶ Sp k} [IsProjective π]

private theorem vanishing_high (ha : A.IsVeryAmple π) (L : Line X) :
    ∀ᶠ n : ℤ in atTop, (A ^ n * L).toMod.Acyclic := by
  have := IsProjective.isProper π
  obtain ⟨ι, _, g, _, e⟩ := ha.exists_closed
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    (Transcendence.PeriodRelations.Proper.Twists.vanishing_affine π g L.fp)
  filter_upwards [eventually_ge_atTop (m : ℤ)] with n hn
  rw [← Int.toNat_of_nonneg (show 0 ≤ n by omega), zpow_natCast]
  exact acyclic_of_iso ((e.pow _).mul (.refl L)) (hm _ (by omega))

/-- Restriction to a Cartier cut gives the full dimension difference in high twists. -/
theorem Cut.eventually {j : Y ⟶ X} [IsClosedImmersion j] {s : Raw X}
    (hc : Cut j B s) (ha : A.IsVeryAmple π) (L : Line X) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * L) - hd π (A ^ n * L / B) =
      hd (j ≫ π) (lineMap j (A ^ n * L)) := by
  filter_upwards [vanishing_high ha (L / B)] with n hn
  exact (hc.restriction π _).2.2 (by rwa [mul_div_assoc])

section Curve

variable [IsIntegral X] [IsAlgClosed k] (π) (hdim : topologicalKrullDim X = 1)
include π hdim

private theorem eventually_zeros (ha : A.IsVeryAmple π) (M : Line X)
    {s : Raw X} (hs : B.Reg s) (hne : s ≠ 0) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * B) - hd π (A ^ n * M) = zeros s := by
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs hne
  filter_upwards [hc.eventually ha (M * B)] with n hn
  rwa [hc.hd_eq_zeros π hdim.le, ← mul_assoc, mul_div_cancel_right] at hn

private theorem eventually_isDegree (ha : A.IsVeryAmple π) (M : Line X)
    {d : ℤ} (h : Vojta.IsDegree (sheaf L) d) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * L) - hd π (A ^ n * M) = d := by
  obtain ⟨N, _, _, hs, hs', ht, ht', rfl⟩ := (isDegree_iff_framed L d).mp h
  filter_upwards [eventually_zeros π hdim ha M hs hs',
    eventually_zeros π hdim ha (M * L) ht ht'] with n h₁ h₂
  rw [← mul_assoc] at h₁ h₂
  omega

/-- After a sufficiently high twist, the difference of section dimensions equals the degree. -/
theorem eventually_degree (ha : A.IsVeryAmple π) (M L : Line X) :
    ∀ᶠ n : ℤ in atTop, hd π (A ^ n * M * L) - hd π (A ^ n * M) = Vojta.degree (sheaf L) :=
  eventually_isDegree π hdim ha M (degree_spec π L)

/-- Every presentation of the degree gives the same integer. -/
theorem isDegree_iff {d : ℤ} : Vojta.IsDegree (sheaf L) d ↔ Vojta.degree (sheaf L) = d := by
  refine ⟨fun h => ?_, fun e => e ▸ degree_spec π L⟩
  obtain ⟨_, ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨_, h₁, h₂⟩ := ((eventually_degree π hdim ha 1 L).and
    (eventually_isDegree π hdim ha 1 h)).exists
  exact h₁.symm.trans h₂

/-- The degree of a line bundle is the total zero count of any nonzero regular section. -/
theorem degree_eq_zeros {s : Raw X} (hs : L.Reg s) (hne : s ≠ 0) :
    Vojta.degree (sheaf L) = zeros s :=
  (isDegree_iff π hdim).mp (isDegree_zeros hs hne)

/-- Degrees add under multiplication of framed lines. -/
theorem degree_mul (L B : Line X) :
    Vojta.degree (sheaf (L * B)) = Vojta.degree (sheaf L) + Vojta.degree (sheaf B) := by
  obtain ⟨_, ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨_, ⟨h₁, h₂⟩, h₃⟩ := (((eventually_degree π hdim ha 1 L).and
    (eventually_degree π hdim ha L B)).and (eventually_degree π hdim ha 1 (L * B))).exists
  rw [mul_one] at h₁ h₃
  rw [← h₁, ← h₂, ← h₃, ← mul_assoc]
  omega

end Curve

section NumericalClass

variable [IsAlgClosed k] (π)
include π

/-- Numerical classes add under multiplication of framed lines. -/
theorem numClass_mul (L B : Line X) :
    Vojta.numClass (sheaf (L * B)) = Vojta.numClass (sheaf L) + Vojta.numClass (sheaf B) := by
  funext c
  have := c.integral
  have := c.closed
  have := IsProjective.of_isClosedImmersion c.i
  rw [Pi.add_apply, numClass_sheaf_apply, numClass_sheaf_apply, numClass_sheaf_apply,
    map_mul, degree_mul (c.i ≫ π) c.dim, Int.cast_add]

private def numHom : Additive (Line X) →+ (Vojta.Curve X → ℝ) :=
  AddMonoidHom.mk' (fun L => Vojta.numClass (sheaf L.toMul)) (fun _ _ => numClass_mul π _ _)

/-- Natural powers of a framed line give natural multiples of its numerical class. -/
theorem numClass_pow (L : Line X) (n : ℕ) :
    Vojta.numClass (sheaf (L ^ n)) = n • Vojta.numClass (sheaf L) :=
  map_nsmul (numHom π) n (Additive.ofMul L)

/-- Integer powers of a framed line give integer multiples of its numerical class. -/
theorem numClass_zpow (L : Line X) (n : ℤ) :
    Vojta.numClass (sheaf (L ^ n)) = n • Vojta.numClass (sheaf L) :=
  map_zsmul (numHom π) n (Additive.ofMul L)

/-- Dividing framed lines subtracts their numerical classes. -/
theorem numClass_div (L B : Line X) :
    Vojta.numClass (sheaf (L / B)) = Vojta.numClass (sheaf L) - Vojta.numClass (sheaf B) :=
  map_sub (numHom π) (Additive.ofMul L) (Additive.ofMul B)

end NumericalClass

/-- Numerical proportionality is preserved by restriction along a closed immersion. -/
theorem numClass_restrict (j : Y ⟶ X) [IsClosedImmersion j]
    {n : ℤ} (h : Vojta.numClass (sheaf L) = n • Vojta.numClass (sheaf A)) :
    Vojta.numClass (sheaf (lineMap j L)) = n • Vojta.numClass (sheaf (lineMap j A)) := by
  funext c
  have := c.closed
  let t : Vojta.Curve X := ⟨c.C, c.integral, c.dim, c.i ≫ j, inferInstance⟩
  have h' := congrFun h t
  change Vojta.numClass (sheaf L) t = n • Vojta.numClass (sheaf A) t at h'
  change Vojta.numClass (sheaf (lineMap j L)) c = n • Vojta.numClass (sheaf (lineMap j A)) c
  simpa only [numClass_sheaf_apply, t, comp_lineMap, MonoidHom.comp_apply] using h'

/-- On an integral curve, numerical proportionality gives the same proportionality of degrees. -/
theorem degree_eq_mul [IsIntegral X] (hdim : topologicalKrullDim X = 1)
    {n : ℤ} (h : Vojta.numClass (sheaf L) = n • Vojta.numClass (sheaf A)) :
    Vojta.degree (sheaf L) = n * Vojta.degree (sheaf A) := by
  let t : Vojta.Curve X := ⟨X, inferInstance, hdim, 𝟙 X, inferInstance⟩
  have h' := congrFun h t
  change Vojta.numClass (sheaf L) t = n • Vojta.numClass (sheaf A) t at h'
  simp only [numClass_sheaf_apply, t, id_lineMap, MonoidHom.id_apply, zsmul_eq_mul,
    ← Int.cast_mul] at h'
  exact Int.cast_injective h'

end AbcDConjecture.Vojta.Geometry.Numerical
