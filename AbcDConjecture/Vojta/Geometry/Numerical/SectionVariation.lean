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
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Numerical.FiniteDifferences
public import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Numerical.DiscreteSections
import Mathlib.Algebra.Group.Basic

/-!
# Section estimates and numerical first variation

The leading finite difference and first variation of section dimensions bound the section loss in a
numerically proportional direction, giving rational effectivity by the telescoping estimate.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry CategoryTheory Filter
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open Vojta (numClass)

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- First variation of the section dimension in a numerically proportional direction. -/
def Variation (π : X ⟶ Sp k) (A : Line X) (d : ℕ) (μ : ℤ) : Prop :=
  ∀ (L : Line X) (n : ℤ), numClass (Bridge.sheaf L) = n • numClass (Bridge.sheaf A) →
    Leading d (fun t => hd π (A ^ t) - hd π (A ^ t / L)) (n * μ)

/-- Section estimates for powers of an ample line and for numerically proportional lines. -/
structure Estimate (π : X ⟶ Sp k) (A : Line X) (d : ℕ) (μ : ℤ) : Prop where
  /-- The leading finite difference is positive. -/
  pos : 0 < μ
  /-- Leading finite difference of the section dimensions of the powers of `A`. -/
  leading : Leading d (fun t => hd π (A ^ t)) μ
  /-- First variation in dimension one less. -/
  variation {d'} : d = d' + 1 → Variation π A d' μ
  /-- Binomial upper bound for the dimension of sections in an integral numerical direction. -/
  bound (L : Line X) (n : ℤ) (h : numClass (Bridge.sheaf L) = n • numClass (Bridge.sheaf A)) :
    hd π L ≤ μ * box d n

/-- In dimension zero, the section dimension is a positive constant independent of the line. -/
lemma Estimate.zero [IsAlgClosed k] [IsIntegral X] (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 0) (A : Line X) :
    Estimate π A 0 (hd π 1) := by
  obtain ⟨_, _⟩ := discrete_of_dim π hdim
  have h (L : Line X) : hd π L = hd π 1 := (hd_discrete π L).trans (hd_discrete π 1).symm
  refine ⟨(eff_iff_hd π).mp eff_one, Eventually.of_forall fun t => h (A ^ t), by simp, ?_⟩
  intro L n _
  rw [box_zero, mul_one, h L]

/-- A bound on the loss of sections at each step gives a section after removing `a` copies
of `B` from `(m + 1) * a` copies of `A`, for some positive `a`. -/
lemma Estimate.qEff_of_step_loss {π : X ⟶ Sp k} [IsProjective π] [IsIntegral X]
    {A B : Line X} {d : ℕ} {μ m : ℤ} (hx : Estimate π A (d + 1) μ) (hm : 0 ≤ m)
    (loss : ∀ a b : ℤ, hd π (A ^ ((m + 1) * a) / B ^ b) -
      hd π (A ^ ((m + 1) * a) / B ^ (b + 1)) ≤ m * μ * box d ((m + 1) * a - m * b)) :
    QEff (A ^ (m + 1) / B) := by
  let g (a b : ℤ) := hd π (A ^ ((m + 1) * a) / B ^ b)
  have hpos := survives_loss g hm hx.pos hx.leading (fun _ => by simp [g]) loss
  obtain ⟨a, ha, ha'⟩ := ((eventually_gt_atTop 0).and hpos).exists
  refine ⟨a.toNat, by omega, (eff_iff_hd π).mpr ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg ha.le, div_zpow, ← zpow_mul]
  exact ha'

end AbcDConjecture.Vojta.Geometry.Numerical
