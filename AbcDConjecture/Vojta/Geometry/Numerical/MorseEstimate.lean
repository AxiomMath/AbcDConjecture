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
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Numerical.FiniteDifferences
public import AbcDConjecture.Vojta.Geometry.Numerical.PureDimension
public import AbcDConjecture.Vojta.Geometry.Numerical.RestrictionInequalities
public import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions
public import AbcDConjecture.Vojta.Geometry.Numerical.SectionVariation
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import AbcDConjecture.Vojta.Geometry.Numerical.DiscreteSections
import AbcDConjecture.Vojta.Geometry.Numerical.HyperplaneSections
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# A Morse estimate for numerical effectivity

Smooth hyperplane sections express the leading difference of the section dimension and its first
variation in terms of degrees on curves. The bounds on section loss give rational effectivity of a
line numerically equivalent to a very ample line.
-/

public section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry _root_.CategoryTheory Filter
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (isIntegral_of_smooth lineMap)
open AbcDConjecture.Transcendence.LineBundle
open Vojta (numClass)

variable {k : Type} [Field k] {X Y : Scheme.{0}}
variable {π : X ⟶ Sp k} [IsProjective π] {A B : Line X} {d : ℕ} {μ ν : ℤ}

/-- Section estimates of the same dimension add over complementary clopen subschemes. -/
lemma Estimate.split {Z : Scheme.{0}}
    (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i]
    (hc : Set.range i = (Set.range j)ᶜ)
    (hy : Estimate (j ≫ π) (lineMap j A) d μ)
    (hz : Estimate (i ≫ π) (lineMap i A) d ν) :
    Estimate π A d (μ + ν) where
  pos := add_pos hy.pos hz.pos
  leading := (hy.leading.add hz.leading).congr (Eventually.of_forall fun t => by
    rw [hd_split π j i hc, map_zpow, map_zpow])
  variation := by
    intro d' e L n h
    rw [mul_add]
    refine ((hy.variation e _ _ (numClass_restrict j h)).add
      (hz.variation e _ _ (numClass_restrict i h))).congr (Eventually.of_forall fun t => ?_)
    rw [hd_split π j i hc, hd_split π j i hc]
    simp only [map_div, map_zpow]
    omega
  bound L n h := by
    rw [hd_split π j i hc, add_mul]
    exact add_le_add (hy.bound _ _ (numClass_restrict j h))
      (hz.bound _ _ (numClass_restrict i h))

variable {j : Y ⟶ X} [IsClosedImmersion j] {s : Raw X}

/-- Restriction to a cut measures the eventual loss of sections in the cutting direction. -/
lemma Cut.diff (hc : Cut j B s) (ha : A.IsVeryAmple π) :
    ∀ᶠ t : ℤ in atTop, hd π (A ^ t) - hd π (A ^ t / B) =
      hd (j ≫ π) ((lineMap j A) ^ t) := by
  simpa only [mul_one, map_zpow] using hc.eventually ha 1

/-- Cutting by `A` takes the backward finite difference of the section dimensions. -/
lemma Cut.leading (hc : Cut j A s) (ha : A.IsVeryAmple π)
    (hy : Estimate (j ≫ π) (lineMap j A) d μ) :
    Leading (d + 1) (fun t => hd π (A ^ t)) μ := by
  refine Leading.succ.mpr (hy.leading.congr ?_)
  filter_upwards [hc.diff ha] with t ht
  rw [zpow_sub_one, ← div_eq_mul_inv, ht]

variable [IsAlgClosed k] [IsIntegral X]

/-- First variation from a cut by `A`: on curves it equals the degree, and in higher
dimension its backward difference is the first variation on the cut. -/
lemma Cut.variation (hc : Cut j A s) (ha : A.IsVeryAmple π)
    (hdim : topologicalKrullDim X = ↑(d + 1))
    (hy : Estimate (j ≫ π) (lineMap j A) d μ) : Variation π A d μ := by
  intro L n h
  cases d with
  | zero =>
    have hd' : topologicalKrullDim X = 1 := by simpa using hdim
    have hdeg (M : Line X) : ∀ᶠ t : ℤ in atTop,
        hd π (A ^ t) - hd π (A ^ t / M) = Vojta.degree (Bridge.sheaf M) := by
      filter_upwards [eventually_degree π hd' ha M⁻¹ M] with t ht
      rwa [← div_eq_mul_inv, div_mul_cancel] at ht
    have em : Vojta.degree (Bridge.sheaf A) = μ := by
      have hly := hy.leading
      rw [Leading] at hly
      obtain ⟨_, h₁, h₂, h₃⟩ := ((hdeg A).and ((hc.diff ha).and hly)).exists
      exact h₁.symm.trans (h₂.trans h₃)
    rw [← em, ← degree_eq_mul hd' h]
    exact hdeg L
  | succ d =>
    refine Leading.succ.mpr ((hy.variation rfl _ _ (numClass_restrict j h)).congr ?_)
    filter_upwards [hc.diff ha, hc.eventually ha L⁻¹] with t h₁ h₂
    rw [← div_eq_mul_inv, map_div, map_zpow, div_right_comm] at h₂
    rw [zpow_sub_one, ← div_eq_mul_inv]
    omega

/-- Section estimates lift from a cut by `A`. Negative numerical degrees have no sections;
for nonnegative degrees the restriction bound and the binomial recursion match. -/
lemma Cut.estimate (hc : Cut j A s) (ha : A.IsVeryAmple π)
    (hdim : topologicalKrullDim X = ↑(d + 1))
    (hy : Estimate (j ≫ π) (lineMap j A) d μ) : Estimate π A (d + 1) μ := by
  have hv := hc.variation ha hdim hy
  refine ⟨hy.pos, hc.leading ha hy, fun e => (Nat.succ.inj e) ▸ hv, ?_⟩
  have negcase (L : Line X) (n : ℤ) (h : numClass (Bridge.sheaf L) = n • numClass (Bridge.sheaf A))
      (hn : n < 0) : hd π L ≤ μ * box (d + 1) n := by
    rw [box_neg _ hn, mul_zero]
    by_contra! hh
    have he := (eff_iff_hd π).mpr hh
    refine (mul_neg_of_neg_of_pos hn hy.pos).not_ge
      ((hv _ _ h).nonneg (Eventually.of_forall fun t => sub_nonneg.mpr ?_))
    simpa only [div_mul_cancel] using hd_le_mul π he (A ^ t / L)
  intro L n h
  rcases lt_or_ge n (-1) with hn | hn
  · exact negcase L n h (by omega)
  induction n, hn using Int.leInduction generalizing L with
  | base => exact negcase _ _ h (by omega)
  | succ n hn ih =>
    have h₁ := ih (L / A) (by
      rw [numClass_div π, h, add_smul, one_smul, add_sub_cancel_right])
    have h₂ := (hc.restriction π L).2.1.trans (hy.bound _ _ (numClass_restrict j h))
    rw [box_step d (by omega), add_sub_cancel_right, mul_add]
    omega

variable (k)

/-- A scheme satisfies the estimates in pure dimension `d` for each smooth projective
structure morphism and each very ample line. -/
def HasEstimate (d : ℕ) (T : Scheme.{0}) : Prop :=
  ∀ (π : T ⟶ Sp k) [IsProjective π] [Smooth π], Pure π d →
    ∀ A : Line T, A.IsVeryAmple π → ∃ μ, Estimate π A d μ

/-- All nonempty schemes satisfy the estimates in pure dimension `d`. -/
def AllEstimate (d : ℕ) : Prop :=
  ∀ (T : Scheme.{0}) [Nonempty T], HasEstimate k d T

omit [IsAlgClosed k] in
private lemma allEstimate_of_connected (d : ℕ)
    (base : ∀ (T : Scheme.{0}) [ConnectedSpace T], HasEstimate k d T) :
    AllEstimate k d := by
  intro T _ π _ _
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian T := ⟨⟩
  refine clopen_induction (X := T) (HasEstimate k d) base ?_ π
  intro U Y Z _ _ _ j _ _ i _ _ hc hy hz ρ _ _ hp A ha
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  obtain ⟨_, hy'⟩ := hy _ (hp.pull j) _ (ha.pull_immersion j)
  obtain ⟨_, hz'⟩ := hz _ (hp.pull i) _ (ha.pull_immersion i)
  exact ⟨_, Estimate.split j i hc hy' hz'⟩

/-- Section estimates for smooth projective schemes, by induction on pure dimension. -/
lemma allEstimate (d : ℕ) : AllEstimate k d := by
  induction d with
  | zero =>
    refine allEstimate_of_connected k 0 ?_
    intro T _ π _ _ hp A _
    have := isIntegral_of_smooth π
    exact ⟨_, Estimate.zero π (by rw [hp.dim]; simp) A⟩
  | succ d ih =>
    refine allEstimate_of_connected k _ ?_
    intro T _ π _ _ hp A ha
    have := isIntegral_of_smooth π
    obtain ⟨_, _, j, _, _, _, hy, _, hc⟩ := hyperplane ha hp
    obtain ⟨_, hy'⟩ := ih _ _ hy _ (ha.pull_immersion j)
    exact ⟨_, hc.estimate ha hp.dim hy'⟩

variable {k}

/-- One-step cost of imposing a hypersurface whose numerical class is `m` times that of `A`. -/
lemma Estimate.loss [Smooth π] (hx : Estimate π A (d + 1) μ) (ha : A.IsVeryAmple π)
    (hp : Numerical.Pure π (d + 1)) (hb : B.IsVeryAmple π)
    (m : ℤ) (h : numClass (Bridge.sheaf B) = m • numClass (Bridge.sheaf A))
    (L : Line X) (n : ℤ) (hl : numClass (Bridge.sheaf L) = n • numClass (Bridge.sheaf A)) :
    hd π L - hd π (L / B) ≤ m * μ * box d n := by
  obtain ⟨_, _, i, _, _, _, hy, _, hc⟩ := hyperplane hb hp
  obtain ⟨v, hv⟩ := allEstimate k d _ _ hy _ (ha.pull_immersion i)
  have e : m * μ = v := ((hx.variation rfl _ _ h).congr (hc.diff ha)).unique hv.leading
  rw [e]
  exact (hc.restriction π L).2.1.trans (hv.bound _ _ (numClass_restrict i hl))

/-- Removing `a` copies of `B` from `(m + 1) * a` copies of `A` does not exhaust all sections
when `a` is large and the numerical class of `B` is `m` times that of `A`. -/
lemma Estimate.morse [Smooth π] (hx : Estimate π A (d + 1) μ) (ha : A.IsVeryAmple π)
    (hp : Numerical.Pure π (d + 1)) (hb : B.IsVeryAmple π)
    (m : ℤ) (hm : 0 ≤ m) (h : numClass (Bridge.sheaf B) = m • numClass (Bridge.sheaf A)) :
    QEff (A ^ (m + 1) / B) := by
  refine hx.qEff_of_step_loss hm fun a b => ?_
  rw [zpow_add_one, ← div_div]
  refine hx.loss ha hp hb m h _ _ ?_
  rw [numClass_div π, numClass_zpow π, numClass_zpow π, h,
    ← mul_smul, mul_comm b, sub_smul]

/-- On a smooth integral projective scheme over an algebraically closed field, a line
numerically equal to a very ample line is rationally effective. -/
theorem qEff_of_numerical [Smooth π] (ha : A.IsVeryAmple π) (L : Line X)
    (h : numClass (Bridge.sheaf L) = numClass (Bridge.sheaf A)) : QEff L := by
  obtain ⟨d, hp⟩ := exists_pure π
  cases d with
  | zero =>
    obtain ⟨_, _⟩ := discrete_of_dim π (by rw [hp.dim]; simp)
    have eq : hd π L = hd π 1 := (hd_discrete π L).trans (hd_discrete π 1).symm
    exact Eff.qEff ((eff_iff_hd π).mpr (eq.symm ▸ (eff_iff_hd π).mp eff_one))
  | succ d =>
    have := IsProjective.isProper π
    obtain ⟨n, hn, hb⟩ := ((eventually_ge_atTop 1).and
      ((ample_of_very ha).eventually_isVeryAmple_mul L⁻¹ π)).exists
    let m : ℤ := (n : ℤ) - 1
    have hm : 0 ≤ m := by dsimp [m]; omega
    rw [← div_eq_mul_inv, ← zpow_natCast, show (n : ℤ) = m + 1 by dsimp [m]; omega] at hb
    obtain ⟨_, hx⟩ := allEstimate k _ _ _ hp _ ha
    have hq := hx.morse ha hp hb m hm (by
      rw [numClass_div π, numClass_zpow π, h, add_smul, one_smul, add_sub_cancel_right])
    rwa [div_div_cancel] at hq

end AbcDConjecture.Vojta.Geometry.Numerical
