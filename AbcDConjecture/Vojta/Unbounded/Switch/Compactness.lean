/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.Height.AdelicBound
public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import AbcDConjecture.Vojta.Unbounded.Switch.AsymptoticBounds
public import AbcDConjecture.Vojta.Unbounded.Switch.BoundedHeightField
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import AbcDConjecture.Vojta.Unbounded.Switch.ValuationsAtVaryingPlaces
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Map

/-!
# Varying-place compactness

A spot of a stage is an ultrafilter of places and associated coarse valuation on
its working field. A comparison in this valuation means the same comparison of
representatives up to an adelic factor, and becomes exact at escaping spots.
`Stage.Spot.compact` combines finite data for each spot into finite data that work
at every place of the late stages.
-/

noncomputable section

open Filter AbcDConjecture.Vojta.Geometry AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Unbounded.Switch.Stage

@[expose] public section

/-- A finitely supported error term, on the places of the rationals. -/
abbrev Error := PlaceBound

/-- A place of a number field at a particular index of the stage. -/
abbrev Site (s : Stage) := Σ i, Place (s.F i)

/-- An ultrafilter of places above the stage's ultrafilter, with its valuation comparison. -/
structure Spot (s : Stage) where
  l : Ultrafilter s.Site
  proj : Tendsto Sigma.fst l.toFilter s.u.toFilter
  O : ValuationSubring s.K
  rat : ∀ q, algebraMap ℚ s.K q ∈ O
  test {x y : s.K} {a b : ∀ i, s.F i} :
    Ultrafield.mk a = s.inc x → Ultrafield.mk b = s.inc y →
      (O.valuation x ≤ O.valuation y ↔ ∃ C : Error,
        ∀ᶠ z in l.toFilter, z.2.abv (a z.1) ≤ Real.exp (C z.2.base) * z.2.abv (b z.1))

end

namespace Spot

variable {s : Stage}

/-- An escaping spot eventually avoids every individual rational place. -/
@[expose] public def Escapes (p : Spot s) : Prop :=
  ∀ v, ∀ᶠ z in p.l.toFilter, z.2.base ≠ v

public lemma test_exact (p : Spot s) (he : p.Escapes) {x y : s.K} {a b : ∀ i, s.F i}
    (ha : Ultrafield.mk a = s.inc x) (hb : Ultrafield.mk b = s.inc y) :
    p.O.valuation x ≤ p.O.valuation y ↔
      ∀ᶠ z in p.l.toFilter, z.2.abv (a z.1) ≤ z.2.abv (b z.1) := by
  refine (p.test ha hb).trans ⟨?_, fun h => ⟨0, by simpa⟩⟩
  rintro ⟨C, hC⟩
  filter_upwards [hC, RationalCharts.eventually_bound_zero p.l he C] with z hz hz'
  rwa [hz', Real.exp_zero, one_mul] at hz

public lemma escapes_of_outside (p : Spot s) {I : Type}
    {x : I → s.K} {S : ∀ i, Finset (Place (s.F i))} (hS : Admissible x S)
    (h : ∀ᶠ z in p.l.toFilter, z.2 ∉ S z.1) : p.Escapes := by
  intro v
  filter_upwards [h, p.proj.eventually (hS.exhaust v)] with z hz he h'
  exact hz (he _ h')

private lemma compact_aux {A B : Type*} {g : Filter A} {f : B → A → Prop}
    [Nonempty B] (hd : Directed (· ≤ ·) f)
    (h : ∀ u : Ultrafilter A, u.toFilter ≤ g → ∃ b, ∀ᶠ z in u.toFilter, f b z) :
    ∃ b, ∀ᶠ z in g, f b z := by
  by_contra bad
  let k b := g ⊓ 𝓟 {z | ¬ f b z}
  have anti {a b} (hab : f a ≤ f b) : k b ≤ k a :=
    inf_le_inf_left _ (principal_mono.mpr (fun z => mt (hab z)))
  have ex : (⨅ b, k b).NeBot := iInf_neBot_of_directed'
    (fun a b => (hd a b).imp fun _ h' => ⟨anti h'.1, anti h'.2⟩)
    (fun b => frequently_iff_neBot.mp (not_eventually.mp (fun hb => bad ⟨_, hb⟩)))
  obtain ⟨u, hu⟩ := exists_ultrafilter_iff.mpr ex
  obtain ⟨b, hb⟩ := h u
    ((hu.trans (iInf_le k (Classical.ofNonempty))).trans inf_le_left)
  have : ∀ᶠ z in u.toFilter, ¬ f b z :=
    le_principal_iff.mp ((hu.trans (iInf_le k b)).trans inf_le_right)
  exact (hb.and this).exists.choose_spec.elim (fun h1 h2 => h2 h1)

/-- For an assertion `f b` on sites depending on auxiliary data `b`:
if it gets weaker on enlarging the data, and for each spot one has some
choice for which the assertion holds at the spot, then there are data
such that, for late stages, the assertion holds at every place. -/
public lemma compact {B : Type*} [Nonempty B] {f : B → s.Site → Prop}
    (hd : Directed (· ≤ ·) f)
    (h : ∀ p : Spot s, ∃ b, ∀ᶠ z in p.l.toFilter, f b z) :
    ∃ b, ∀ᶠ i in s.u.toFilter, ∀ v, f b ⟨i, v⟩ := by
  have he : ∃ b, ∀ᶠ z in comap Sigma.fst s.u.toFilter, f b z := by
    apply compact_aux hd
    intro u hu
    have hp := map_le_iff_le_comap.mpr hu
    obtain ⟨O, hr, ht⟩ := RationalCharts.exists_spot s.inc u hp
    exact h ⟨u, hp, O, hr, ht⟩
  exact he.imp fun _ hb => (eventually_comap.mp hb).mono fun _ hv _ => hv _ rfl

end Spot
end AbcDConjecture.Vojta.Unbounded.Switch.Stage
