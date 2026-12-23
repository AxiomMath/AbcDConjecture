/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.ModelChart
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Arith.Place.Infinity
import AbcDConjecture.Vojta.Comparison.CompletedModel
import AbcDConjecture.Vojta.Comparison.Frames
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.Reduction
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Defs
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Tactic.Ring

/-!
# Arithmetic model charts and the height formula

At a finite place a chart compares each model section's value with its restricted value by a
single nonzero scalar. The scalar can be computed from a raw frame at the reduction.
-/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw pt)
open AbcDConjecture.Transcendence.LineBundle
open AbcDConjecture.Transcendence.Arith (FinPlace)

namespace AbcDConjecture.Vojta.Comparison

open Geometry.Bridge (sheaf)

variable {k F : Type} [Field k] [Field F] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
  {L : Line X} {M : X.Modules} {m : Model π M} {e : M ≅ sheaf L}

private lemma evalRaw_mul_ratio {Y : Scheme.{0}} {R T : Type}
    [CommRing R] [IsLocalRing R] [CommRing T] [IsLocalRing T]
    (y : Spec (.of R) ⟶ Y) (i : R →+* T) {N : Line Y} (u : (Raw Y)ˣ) {s : Raw Y}
    (hu : N.RegAt (y (IsLocalRing.closedPoint R)) u.val)
    (hs : N.RegAt (y (IsLocalRing.closedPoint R)) s) :
    evalRaw (Spec.map (CommRingCat.ofHom i) ≫ y) s =
      evalRaw (Spec.map (CommRingCat.ofHom i) ≫ y) u.val * i (evalRaw y ((↑u⁻¹ : Raw Y) * s)) := by
  let p : pt Y R := ⟨y⟩
  change (p.map i).eval s = (p.map i).eval u.val * i (p.eval _)
  rw [← p.eval_map_of_reg i _ (hu.frame_iff'.mp hs), ← map_mul, Units.mul_inv_cancel_left]

variable [NumberField F] [Algebra k F]

/-- A raw frame at the reduction is a lattice generator: the same scalar compares all local
sections with their restrictions. -/
public theorem Chart.lattice_comparison (c : Chart m e) (x : Pt π F)
    (w : HeightOneSpectrum (𝓞 F)) (y : Spec (.of (w.adicCompletionIntegers F)) ⟶ m.Y)
    (hy : Extends m x w y) (u : (Raw m.Y)ˣ)
    (hu : c.extension.RegAt (y (IsLocalRing.closedPoint _)) u.val) :
    let z := algebraMap F (w.adicCompletion F)
        (evalRaw x.val c.unit.val * evalRaw (x.val ≫ m.j) u.val)
    z ≠ 0 ∧ ∀ (U : m.Y.Opens) (_ : y (IsLocalRing.closedPoint _) ∈ U) (s : Γ(m.ext, U)),
      ∃ hx, algebraMap F (w.adicCompletion F)
        (Vojta.value (coord e) (restrictSection m s) x.val hx) =
          z * (w.adicCompletionIntegers F).subtype
            (evalRaw y ((↑u⁻¹ : Raw m.Y) * raw c.present s)) := by
  let R := w.adicCompletionIntegers F
  let ι := algebraMap F (w.adicCompletion F)
  have hy' : Spec.map (CommRingCat.ofHom R.subtype) ≫ y =
      Spec.map (CommRingCat.ofHom ι) ≫ (x.val ≫ m.j) := hy
  refine ⟨((c.unit.isUnit.map (evalRaw x.val)).mul
    (u.isUnit.map (evalRaw (x.val ≫ m.j)))).map ι |>.ne_zero, fun U h s => ?_⟩
  have hspec := pt.specializes_support_map (⟨y⟩ : pt m.Y R) R.subtype
  change (Spec.map (CommRingCat.ofHom R.subtype) ≫ y) (IsLocalRing.closedPoint _) ⤳ _ at hspec
  rw [hy'] at hspec
  let q : pt m.Y F := ⟨x.val ≫ m.j⟩
  change (q.map ι).support ⤳ _ at hspec
  rw [q.support_map ι] at hspec
  have hx := hspec.mem_open U.isOpen h
  refine ⟨hx, ?_⟩
  have hratio := evalRaw_mul_ratio y R.subtype u hu (raw_regOn c.present s h)
  rw [hy'] at hratio
  change ι (Vojta.value (coord e) (restrictSection m s) x.val hx) = _
  rw [c.value x.val s hx, map_mul, map_mul, mul_assoc]
  congr 1
  have heval (r : Raw m.Y) :
      evalRaw (Spec.map (CommRingCat.ofHom ι) ≫ (x.val ≫ m.j)) r =
        ι (evalRaw (x.val ≫ m.j) r) := q.eval_map ι r
  simpa only [heval] using hratio

/-- The denominator expressing a fibre vector in a raw frame on the arithmetic model. -/
@[expose] public noncomputable def Chart.frameValue (c : Chart m e) (x : Pt π F)
    (u : (Raw m.Y)ˣ) : F :=
  evalRaw x.val c.unit.val * evalRaw (x.val ≫ m.j) u.val

omit [NumberField F] in
/-- A raw frame has nonzero generic value. -/
public lemma Chart.frameValue_ne_zero (c : Chart m e) (x : Pt π F) (u : (Raw m.Y)ˣ) :
    c.frameValue x u ≠ 0 :=
  ((c.unit.isUnit.map (evalRaw x.val)).mul (u.isUnit.map (evalRaw (x.val ≫ m.j)))).ne_zero

/-- A raw frame at the reduction computes the local order predicate over the completed ring.
The resulting valuation can be taken in the original number field. -/
public lemma Chart.isOrder_iff (c : Chart m e) (x : Pt π F) (w : HeightOneSpectrum (𝓞 F))
    (y : Spec (.of (w.adicCompletionIntegers F)) ⟶ m.Y) (hy : Extends m x w y)
    (u : (Raw m.Y)ˣ) (hu : c.extension.RegAt (y (IsLocalRing.closedPoint _)) u.val)
    (a : F) (n : ℤ) :
    IsOrder m (coord e) x w a n ↔ w.valuation F (a / c.frameValue x u) = WithZero.exp (-n) := by
  let v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
  let R := w.adicCompletionIntegers F
  let ι := algebraMap F (w.adicCompletion F)
  obtain ⟨_, hsec⟩ := c.lattice_comparison x w y hy u hu
  have hval (U : m.Y.Opens) (h : y (IsLocalRing.closedPoint _) ∈ U) (s : Γ(m.ext, U))
      (hs : Generates m.ext s _ h) : ∃ hx,
      v (ι (a / Vojta.value (coord e) (restrictSection m s) x.val hx)) =
        w.valuation F (a / c.frameValue x u) := by
    obtain ⟨hx, he⟩ := hsec U h s
    have hr : IsUnit (evalRaw y (raw c.present s)) :=
      ((raw_generates c.present s _ h).mp hs).map (Scheme.stalkClosedPointTo y).hom
    have hunit : IsUnit (evalRaw y ((↑u⁻¹ : Raw m.Y) * raw c.present s)) := by
      rw [map_mul]
      exact ((u⁻¹).isUnit.map (evalRaw y)).mul hr
    have hR : v.Integers R := Valuation.integer.integers _
    have h1 : v (R.subtype (evalRaw y ((↑u⁻¹ : Raw m.Y) * raw c.present s))) = 1 :=
      hR.isUnit_iff_valuation_eq_one.mp hunit
    refine ⟨hx, ?_⟩
    change ι (Vojta.value (coord e) (restrictSection m s) x.val hx) =
      ι (c.frameValue x u) * R.subtype _ at he
    rw [map_div₀, he, map_div₀, map_mul, h1, mul_one, ← map_div₀, ← map_div₀]
    exact w.valuedAdicCompletion_eq_valuation' _
  constructor
  · intro hn
    obtain ⟨U, h, s, hs⟩ := isLine_frame m.ext m.line (y (IsLocalRing.closedPoint _))
    obtain ⟨_, h₁⟩ := hn y hy U h s hs
    obtain ⟨_, h₂⟩ := hval U h s (hs _ h)
    exact h₂.symm.trans h₁
  · intro hn y' hy' U h s hs
    have ee : y' = y := (extendsOne m x w).unique hy' hy
    subst y'
    obtain ⟨hx, h₂⟩ := hval U h s (hs _ h)
    exact ⟨hx, h₂.trans hn⟩

/-- The chosen order of a nonzero vector is the negative logarithm of the multiplicative
valuation of its coordinate relative to a raw frame at the reduction. -/
public lemma Chart.localOrder (c : Chart m e) (x : Pt π F) (w : HeightOneSpectrum (𝓞 F))
    (y : Spec (.of (w.adicCompletionIntegers F)) ⟶ m.Y) (hy : Extends m x w y)
    (u : (Raw m.Y)ˣ) (hu : c.extension.RegAt (y (IsLocalRing.closedPoint _)) u.val)
    (a : F) (ha : a ≠ 0) :
    ord m (coord e) x w a = -WithZero.log (w.valuation F (a / c.frameValue x u)) := by
  let q := w.valuation F (a / c.frameValue x u)
  have hq : q ≠ 0 := (map_ne_zero _).mpr (div_ne_zero ha (c.frameValue_ne_zero x u))
  have hex : IsOrder m (coord e) x w a (-WithZero.log q) :=
    (c.isOrder_iff x w y hy u hu _ _).mpr (by rw [neg_neg, WithZero.exp_log hq])
  have hord : IsOrder m (coord e) x w a (ord m (coord e) x w a) :=
    Classical.epsilon_spec ⟨_, hex⟩
  have hv := (c.isOrder_iff x w y hy u hu ..).mp hord
  change q = WithZero.exp (-ord m (coord e) x w a) at hv
  rw [← WithZero.exp_log hq] at hv
  exact neg_eq_iff_eq_neg.mp (WithZero.exp_inj.mp hv).symm

section ValuationRing

/-- Completing the valuation ring preserves the reduction of its model point. -/
public lemma modelExtension_completion (x : Pt π F) (w : FinPlace F)
    (y : Spec (.of (w.valuation F).valuationSubring) ⟶ m.Y)
    (hy : Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ y = x.val ≫ m.j) :
    ∃ z, Extends m x w z ∧ z (IsLocalRing.closedPoint _) = y (IsLocalRing.closedPoint _) := by
  let S := (w.valuation F).valuationSubring
  let R := w.adicCompletionIntegers F
  let ι := algebraMap F (w.adicCompletion F)
  let i := (ι.comp S.subtype).codRestrict R (fun a =>
    (w.valuedAdicCompletion_eq_valuation' (a : F)).trans_le a.property)
  have hi : IsLocalHom i := by
    have hs : (w.valuation F).Integers S := Valuation.integer.integers _
    let v : Valuation (w.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
    have hr : v.Integers R := Valuation.integer.integers _
    constructor
    intro a ha
    exact hs.isUnit_iff_valuation_eq_one.mpr
      ((w.valuedAdicCompletion_eq_valuation' (a : F)).symm.trans
        (hr.isUnit_iff_valuation_eq_one.mp ha))
  refine ⟨Spec.map (CommRingCat.ofHom i) ≫ y, ?_, ?_⟩
  · change Spec.map (CommRingCat.ofHom R.subtype) ≫ Spec.map (CommRingCat.ofHom i) ≫ y =
      Spec.map (CommRingCat.ofHom ι) ≫ x.val ≫ m.j
    rw [← Spec.map_comp_assoc, ← hy, ← Spec.map_comp_assoc]
    rfl
  · have hcp : Spec.map (CommRingCat.ofHom i) (IsLocalRing.closedPoint R) =
        IsLocalRing.closedPoint S := Spec_closedPoint
    exact congrArg y hcp

/-- The raw frame at the uncompleted reduction computes the same order as in the sheaf model. -/
public lemma Chart.localOrder_uncompleted (c : Chart m e) (x : Pt π F) (w : FinPlace F)
    (y : Spec (.of (w.valuation F).valuationSubring) ⟶ m.Y)
    (hy : Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ y = x.val ≫ m.j)
    (u : (Raw m.Y)ˣ) (hu : c.extension.RegAt (y (IsLocalRing.closedPoint _)) u.val)
    (a : F) (ha : a ≠ 0) :
    ord m (coord e) x w a = -WithZero.log (w.valuation F (a / c.frameValue x u)) := by
  obtain ⟨z, hz, hzy⟩ := modelExtension_completion x w y hy
  exact c.localOrder x w z hz u (hzy.symm ▸ hu) a ha

end ValuationRing

end AbcDConjecture.Vojta.Comparison
