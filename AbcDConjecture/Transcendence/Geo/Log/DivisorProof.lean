/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.DivisorSpec
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Ideal.FG
import AbcDConjecture.Transcendence.Geo.Ideal.Point
import AbcDConjecture.Transcendence.Geo.Log.Divisors
import AbcDConjecture.Transcendence.Geo.Log.LogSch
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Closed
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Comparison with the divisorial log structure

Over a field, the local equations of an SNC boundary generate the full divisorial log structure.
-/

public section

namespace AbcDConjecture.Transcendence.LogSch

open AbcDConjecture CategoryTheory _root_.AlgebraicGeometry Filter Topology
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{0}} {x : X} {ι : Type} {D : ι → X.IdealSheafData}

private abbrev off (D : ι → X.IdealSheafData) := {x : X | ∀ i, x ∉ (D i).support}

private lemma factor_mem {R : Type} [CommRing R] [IsDomain R] {z : ι → R}
    {M : Submonoid R}
    (h : ∀ i, IsUnit (z i) ∨ Prime (z i)) (hz : ∀ i, z i ∈ M)
    (hu : ∀ a : R, IsUnit a → a ∈ M)
    {a b : R} (hb : b ∈ Submonoid.closure (Set.range z)) (hd : a ∣ b) :
    a ∈ M := by
  induction hb using Submonoid.closure_induction_left generalizing a with
  | one => exact hu _ (isUnit_of_dvd_one hd)
  | mul_left p hp b _ ih =>
    obtain ⟨i, rfl⟩ := hp
    rcases h i with u | p
    · exact ih (hd.trans (by simpa using mul_dvd_mul (u.dvd : z i ∣ 1) (dvd_refl b)))
    obtain ⟨c, e⟩ := hd
    rcases p.dvd_or_dvd (show z i ∣ a * c from ⟨_, e.symm⟩) with ⟨a', rfl⟩ | ⟨c', rfl⟩
    · exact mul_mem (hz i) (ih ((mul_dvd_mul_iff_left p.ne_zero).mp ⟨_, e⟩))
    · rw [mul_left_comm a] at e
      exact ih ⟨_, mul_left_cancel₀ p.ne_zero e⟩

private lemma divides [Fintype ι] {a : X.presheaf.stalk x} (ha : a ∈ divisorialSub X (off D) x)
    (z : ι → X.presheaf.stalk x) (hz : ∀ i, (D i).stalk x = Ideal.span {z i}) :
    ∃ n : ℕ, a ∣ (∏ i, z i) ^ n := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff]
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hP, h⟩
  let : P.IsPrime := h
  by_contra hb
  obtain ⟨s, hs, rfl⟩ := exists_regAt X a
  let y := (ptOs X x).map (algebraMap _ P.ResidueField)
  have hgen : y.support ⤳ x :=
    ((ptOs X x).specializes_support_map _).trans (by rw [pt.support_ptOs])
  have hy : y.support ∈ off D := by
    intro i
    have hi : z i ∉ P := fun hm => hb (P.mem_of_dvd
      (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) hm)
    rw [← eval_ne_top_iff, not_ne_iff]
    dsimp only [y]
    rw [eval_map, eval_ptOs, hz, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact Ne.isUnit (mt Ideal.algebraMap_residueField_eq_zero.mp hi)
  have e := (mem_divisorialSub _ _ hs).mp ha
  have hu : IsUnit (s y.support) := (e.filter_mono hgen).self_of_nhds hy
  have he : IsUnit (y.eval s) := hu.map y.evalOs
  dsimp only [y] at he
  rw [pt.eval_map_of_reg, pt.eval_ptOs] at he
  · exact he.ne_zero (Ideal.algebraMap_residueField_eq_zero.mpr (hP (Ideal.subset_span rfl)))
  · rwa [pt.support_ptOs]

variable {K : Type} [Field K] {f : X ⟶ Sp K}

private lemma label_prime (h : f.SNC D) (i : ι) (hx : x ∈ (D i).support) :
    ((D i).stalk x).IsPrime := by
  obtain ⟨y, rfl⟩ := (D i).range_subschemeι.ge hx
  have := (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1
  have := ((D i).subschemeι ≫ f).isDomain_os y
  rw [← ker_mapOs_subschemeι]
  exact RingHom.ker_isPrime _

private lemma compare_sub (h : f.SNC D) (x : X) :
    divisorialSub X (off D) x = divisorsSub D x := by
  apply le_antisymm
  · intro a ha
    have := h.smooth
    have := f.isDomain_os x
    have := h.finite
    let := Fintype.ofFinite ι
    choose z hn hz using (h.sncAt x).principal
    obtain ⟨n, hb⟩ := divides ha z hz
    refine factor_mem (z := z) ?_ ?_ (fun _ => mem_divisorsSub_of_isUnit D) ?_ hb
    · intro i
      by_cases hx : x ∈ (D i).support
      · right
        rw [← Ideal.span_singleton_prime (nonZeroDivisors.ne_zero (hn i)), ← hz]
        exact label_prime h i hx
      · left
        simpa [mem_support_iff_stalk_ne_top, hz, Ideal.span_singleton_eq_top] using hx
    · exact fun i => mem_divisorsSub_of_fg D (mem_monomials D i) (h.fg i) (hz i)
    · exact pow_mem (prod_mem fun i _ => Submonoid.subset_closure (Set.mem_range_self (f := z) i)) n
  · rintro _ ⟨I, hI, s, hs, rfl, e⟩
    rw [mem_divisorialSub X _ hs]
    filter_upwards [hs.eventually, e.eventually_nhds] with y hy ey
    intro ho
    exact trivialAt_ofDivisors D ho ⟨s y, I, hI, s, hy, rfl, ey⟩

/-- For an SNC family over a field, the labelled and divisorial log structures agree. -/
theorem DivisorFacts.assemblyStep : DivisorFacts where
  equal h := by
    dsimp only [divisorial, ofDivisors]
    congr 1
    exact funext (compare_sub h)

end AbcDConjecture.Transcendence.LogSch
