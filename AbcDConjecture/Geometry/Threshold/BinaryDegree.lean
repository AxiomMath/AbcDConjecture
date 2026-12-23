/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.BinaryForms
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Identities.PowerSumSpan
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Geometry.Coordinate
import AbcDConjecture.Geometry.Threshold.BinaryMarks
import AbcDConjecture.Geometry.Threshold.BinaryScaledProj
import AbcDConjecture.Geometry.Threshold.ChartedSections
import AbcDConjecture.Geometry.Threshold.CurveNumerical
import AbcDConjecture.Geometry.Threshold.MarkedLineFunctions
import AbcDConjecture.Geometry.Threshold.MarkedLineSNC
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Insert
import Mathlib.GroupTheory.MonoidLocalization.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Polynomial.Ideal

/-! # The degree of the reference line on the binary curve -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AbcDConjecture.Vojta.Comparison

namespace AbcDConjecture.Threshold.BinaryCurve

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

section Degree

open HomogeneousLocalization

variable {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) {γ : ℕ → ℤ}
variable (hγ : ∀ i ≤ n - 2, γ i ≠ 0) (hsum : ∑ j, browkinBrzezinskiForms n γ j = 0)

local notation "P" => Proj (homogeneousSubmodule (Fin 2) K)
local notation "B" => homogeneousSubmodule (Fin 2) K
local notation "A" => homogeneousSubmodule (Fin n) K
local notation "a" => (2 * n - 3)

omit [CharZero K] in
private theorem line_germ_parameter [IsIntegral P] (p : P) (hp : p ∈ (referenceChart K 2 1).1)
    (hz : p ∉ Proj.basicOpen B (X 0)) :
    let t := (P).presheaf.germ _ p hp (chartLinearSection K 2 1 ⟨X 0, isHomogeneous_X K 0⟩)
    Ideal.span {t} = IsLocalRing.maximalIdeal ((P).presheaf.stalk p) ∧ t ≠ 0 := by
  intro t
  obtain ⟨e, _, hX⟩ := line_chart K 1 0 (by decide)
  let U := referenceChart K 2 1
  let E : Polynomial K ≃+* Γ(P, U) := e.trans
    ((Proj.basicOpenIsoAway B _ (isHomogeneous_X K 1) Nat.one_pos).commRingCatIsoToRingEquiv)
  have hE : E Polynomial.X = chartLinearSection K 2 1 ⟨X 0, isHomogeneous_X K 0⟩ :=
    congrArg (fun z => Proj.awayToSection B (X 1) z) hX
  let m := U.2.primeIdealOf ⟨p, hp⟩
  let J : Ideal Γ(P, U) := Ideal.span {E Polynomial.X}
  have hJ : J.IsMaximal := by
    have hM : (Ideal.span {(Polynomial.X : Polynomial K)}).IsMaximal := by
      rw [← show RingHom.ker (Polynomial.evalRingHom (0 : K)) = Ideal.span {Polynomial.X} by
        rw [Polynomial.ker_evalRingHom, map_zero, sub_zero]]
      exact RingHom.ker_isMaximal_of_surjective _ fun b => ⟨Polynomial.C b, by simp⟩
    change (Ideal.span {E Polynomial.X}).IsMaximal
    simpa only [Ideal.map_span, Set.image_singleton] using
      (Ideal.map_isMaximal_of_equiv E (p := Ideal.span {(Polynomial.X : Polynomial K)}))
  let G : Γ(P, U) →+* (P).presheaf.stalk p := ((P).presheaf.germ U.1 p hp).hom
  let : Algebra Γ(P, U) ((P).presheaf.stalk p) := G.toAlgebra
  let : IsLocalization.AtPrime ((P).presheaf.stalk p) m.asIdeal :=
    U.2.isLocalization_stalk ⟨p, hp⟩
  have hnU : ¬ IsUnit (G (E Polynomial.X)) := by
    rw [hE]
    exact fun h => hz ((isUnit_germ_chartLinearSection K 2 1
      ⟨X 0, isHomogeneous_X K 0⟩ p hp).mp h)
  have hle : J ≤ m.asIdeal := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    by_contra hn
    exact hnU ((IsLocalization.AtPrime.isUnit_to_map_iff ((P).presheaf.stalk p) m.asIdeal _).mpr hn)
  have heq := hJ.eq_of_le m.isPrime.ne_top hle
  constructor
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m.asIdeal ((P).presheaf.stalk p), ← heq]
    change Ideal.span {t} = (Ideal.span {E Polynomial.X}).map G
    rw [Ideal.map_span, Set.image_singleton, hE]
  · change G (chartLinearSection K 2 1 _) ≠ 0
    rw [← hE, map_ne_zero_iff _ (germ_injective_of_isIntegral P p hp),
      map_ne_zero_iff _ E.injective]
    exact Polynomial.X_ne_zero

private local instance projPoint_prime {d : ℕ} (q : Proj (homogeneousSubmodule (Fin d) K)) :
    q.asHomogeneousIdeal.toIdeal.IsPrime := q.isPrime

omit [CharZero K] in
/-- Transfer the calculation in homogeneous localizations to the scheme stalks. -/
private theorem reference_germ_power (g : P ⟶ Proj A) (p : P)
    (hp : p ∈ (referenceChart K 2 1).1) (j : Fin n) (hj : g p ∈ (referenceChart K n j).1)
    (m : ℕ)
    (u : AtPrime A (g p).asHomogeneousIdeal.toIdeal →+* AtPrime B p.asHomogeneousIdeal.toIdeal)
    (hu : (Proj.stalkIso A (g p)).hom ≫ CommRingCat.ofHom u ≫ (Proj.stalkIso B p).inv =
      g.stalkMap p)
    (he : u (mk ⟨1, referenceForm K n, ⟨X j, isHomogeneous_X K j⟩, hj⟩) =
      (mk (𝒜 := B) (x := p.asHomogeneousIdeal.toIdeal.primeCompl)
        ⟨1, ⟨X 0, isHomogeneous_X K 0⟩, ⟨X 1, isHomogeneous_X K 1⟩, hp⟩) ^ m) :
    g.stalkMap p ((Proj A).presheaf.germ _ (g p) hj (referenceEquation K n j)) =
      ((P).presheaf.germ _ p hp (chartLinearSection K 2 1 ⟨X 0, isHomogeneous_X K 0⟩)) ^ m := by
  let w : (Proj A).presheaf.stalk (g p) :=
    (Proj A).presheaf.germ _ (g p) hj (referenceEquation K n j)
  let t : (P).presheaf.stalk p :=
    (P).presheaf.germ _ p hp (chartLinearSection K 2 1 ⟨X 0, isHomogeneous_X K 0⟩)
  have hw : Proj.stalkIso' A (g p) w = mk ⟨1, referenceForm K n, ⟨X j, isHomogeneous_X K j⟩, hj⟩ :=
    (Proj.stalkIso'_germ A _ (g p) hj _).trans rfl
  have ht : Proj.stalkIso' B p t =
      mk ⟨1, ⟨X 0, isHomogeneous_X K 0⟩, ⟨X 1, isHomogeneous_X K 1⟩, hp⟩ :=
    (Proj.stalkIso'_germ B _ p hp _).trans rfl
  have h := congrArg (fun F : (Proj A).presheaf.stalk (g p) ⟶ (P).presheaf.stalk p ↦ F w) hu
  change (Proj.stalkIso' B p).symm (u (Proj.stalkIso' A (g p) w)) = g.stalkMap p w at h
  change g.stalkMap p w = t ^ m
  apply (Proj.stalkIso' B p).injective
  calc
    Proj.stalkIso' B p (g.stalkMap p w) = u (Proj.stalkIso' A (g p) w) :=
      (congrArg (Proj.stalkIso' B p) h.symm).trans (RingEquiv.apply_symm_apply _ _)
    _ = u (mk ⟨1, referenceForm K n, ⟨X j, isHomogeneous_X K j⟩, hj⟩) := congrArg u hw
    _ = (Proj.stalkIso' B p t) ^ m := he.trans (congrArg (· ^ m) ht.symm)
    _ = Proj.stalkIso' B p (t ^ m) := ((Proj.stalkIso' B p).map_pow t m).symm

private theorem bb_stalk_fraction (p : P) (hp : p ∈ (referenceChart K 2 1).1) :
    let g := bbMap K n hn γ hγ hsum
    let j : Fin n := ⟨0, by omega⟩
    ∃ hj : g p ∈ (referenceChart K n j).1,
      g.stalkMap p ((Proj A).presheaf.germ _ (g p) hj (referenceEquation K n j)) =
        ((P).presheaf.germ _ p hp (chartLinearSection K 2 1 ⟨X 0, isHomogeneous_X K 0⟩)) ^ a := by
  intro g j
  let q : ProjectiveSpectrum B := p
  let f := bbSubst K n hn γ
  let hf := @bbSubst_homog K _ _ n hn γ hγ
  let hc := bbSubst_cover K n hn γ hsum
  have ha : 0 < a := by omega
  let q' := scaledPoint f hf ha hc q
  have hj : f (X j) = X 1 ^ a := by
    change bbSubst K n hn γ (X j) = _
    rw [bbSubst, eval₂Hom_X', show j.succ = 1 from
      Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n + 1)).symm, bbForm_one]
  have hden : X j ∉ q'.asHomogeneousIdeal.toIdeal := by
    change f (X j) ∉ q.asHomogeneousIdeal.toIdeal
    rw [hj]
    exact fun hz => hp (q.isPrime.mem_of_pow_mem _ hz)
  refine ⟨hden, reference_germ_power g p hp j hden a (scaledLocal f hf ha hc q) ?_ ?_⟩
  · exact scaled_stalk f hf ha hc q
  · apply val_injective
    rw [val_pow]
    change Localization.mk (f (zeroSumCoord K n 0)) ⟨f (X j), _⟩ =
      (Localization.mk (X 0) ⟨X 1, hp⟩) ^ a
    rw [Localization.mk_pow]
    exact congrArg₂ Localization.mk
      ((bbSubst_coord K n hn γ hsum 0).trans (bbForm_zero K n hn γ)) (Subtype.ext hj)

private theorem mult_zero_of_unit_coordinate {Y : Scheme.{0}} {L : Y.Modules}
    (v : Γ(L, ⊤)) (x : Y)
    (b : (L.presheaf.stalk x : Type) ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (hb : IsUnit (b (L.presheaf.germ ⊤ x trivial v))) : Vojta.mult L v x = 0 := by
  let I : Ideal (Y.presheaf.stalk x) := ⊤
  have hmap : (Submodule.span (Y.presheaf.stalk x) {L.presheaf.germ ⊤ x trivial v}).map
      b.toLinearMap = I := by
    rw [Submodule.map_span, Set.image_singleton]
    exact Ideal.span_singleton_eq_top.mpr hb
  exact (Submodule.Quotient.equiv _ I b hmap).length_eq.trans Module.length_eq_zero

private theorem section_ne_zero_of_coordinate {Y : Scheme.{0}} {L : Y.Modules}
    (v : Γ(L, ⊤)) (x : Y)
    (b : (L.presheaf.stalk x : Type) ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x)
    (hb : b (L.presheaf.germ ⊤ x trivial v) ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact hb (by rw [map_zero, map_zero])

omit [CharZero K] in
include hn in
/-- A pulled-back reference section with the indicated chart equation and no other zeros
has degree equal to the exponent in that equation. -/
private theorem degree_of_reference_germ_power [IsIntegral P] [IsAlgClosed K]
    {H : (Proj A).Modules} (hH : Vojta.LineOf (referenceDivisor K n) H)
    (g : P ⟶ Proj A) (m : ℕ)
    (hfraction : ∀ (p : P) (hp : p ∈ (referenceChart K 2 1).1),
      ∃ (j : Fin n) (hj : g p ∈ (referenceChart K n j).1),
        g.stalkMap p ((Proj A).presheaf.germ _ (g p) hj (referenceEquation K n j)) =
          ((P).presheaf.germ _ p hp (chartLinearSection K 2 1 ⟨X 0, isHomogeneous_X K 0⟩)) ^ m)
    (haway : ∀ x : P, x ∈ Proj.basicOpen B (X 0) →
      (referenceForm K n).val ∉ (g x).asHomogeneousIdeal.toIdeal) :
    Vojta.degree ((Scheme.Modules.pullback g).obj H) = (m : ℤ) := by
  classical
  let L := (Scheme.Modules.pullback g).obj H
  obtain ⟨s, hs⟩ := charted_sections K n hn H hH g
  let v := s (referenceForm K n)
  obtain ⟨p, hpclosed, hpuniq⟩ := line_mark K 1 0 (by decide) 0
  simp only [map_zero, zero_mul, sub_zero] at hpuniq
  have hz (x : P) : x ∉ Proj.basicOpen B (X 0) ↔ x = p := by
    have hzx : x ∉ Proj.basicOpen B (X 0) ↔ x ∈ ProjectiveSpectrum.zeroLocus B {X 0} := by
      change (¬ X 0 ∉ x.asHomogeneousIdeal.toIdeal) ↔
        {X 0} ⊆ (x.asHomogeneousIdeal.toIdeal : Set (MvPolynomial (Fin 2) K))
      rw [not_not, Set.singleton_subset_iff]
      rfl
    rw [hzx, hpuniq]
    rfl
  have hU : p ∈ (referenceChart K 2 1).1 := by
    obtain ⟨i, hi⟩ := exists_mem_referenceChart K 2 p
    fin_cases i
    · exact False.elim (((hz p).mpr rfl) hi)
    · exact hi
  let t := (P).presheaf.germ _ p hU (chartLinearSection K 2 1 ⟨X 0, isHomogeneous_X K 0⟩)
  obtain ⟨ht, ht₀⟩ := line_germ_parameter p hU ((hz p).mpr rfl)
  obtain ⟨j, hj, hfrac⟩ := hfraction p hU
  obtain ⟨e, he⟩ := hs p j hj
  have heval : e (L.presheaf.germ ⊤ p trivial v) = t ^ m :=
    (he (referenceForm K n)).trans hfrac
  let : IsDiscreteValuationRing ((P).presheaf.stalk p) := projectiveLine_stalk_dvr K p hpclosed
  have hpin : Vojta.mult L v p = (m : ℕ∞) := by
    apply mult_eq_of_span_maximalIdeal_pow v p e
    rw [heval, ← Ideal.span_singleton_pow]
    exact congrArg (· ^ m) ht
  have hunit (x : P) (hne : x ≠ p) (i : Fin n) (hi : g x ∈ (referenceChart K n i).1) :
      IsUnit (g.stalkMap x ((Proj A).presheaf.germ _ (g x) hi (referenceEquation K n i))) := by
    apply IsUnit.map (g.stalkMap x).hom
    exact (isUnit_germ_chartLinearSection K n i (referenceForm K n) (g x) hi).mpr
      (haway x (not_not.mp (fun hx ↦ hne ((hz x).mp hx))))
  have hout (x : P) (hne : x ≠ p) : Vojta.mult L v x = 0 := by
    obtain ⟨i, hi⟩ := exists_mem_referenceChart K n (g x)
    obtain ⟨b, hb⟩ := hs x i hi
    exact mult_zero_of_unit_coordinate v x b ((hb (referenceForm K n)).symm ▸ hunit x hne i hi)
  have hv : v ≠ 0 := section_ne_zero_of_coordinate v p e (heval.symm ▸ pow_ne_zero _ ht₀)
  have hL : Vojta.IsLine L := Vojta.Comparison.isLine_pull g H hH.1
  rw [projectiveLine_degree_section K L hL v hv, Vojta.zeros,
    finsum_eq_sum_of_support_subset (s := {p}), Finset.sum_singleton, hpin, ENat.toNat_natCast]
  intro x hx
  by_contra h
  apply hx
  change (Vojta.mult L v x).toNat = 0
  rw [hout x (by simpa using h), ENat.toNat_zero]

/-- The reference form pulls back to one zero of multiplicity `2 * n - 3`. -/
public theorem bb_degree [IsIntegral P] [IsAlgClosed K]
    {H : (Proj A).Modules} (hH : Vojta.LineOf (referenceDivisor K n) H) :
    let g := bbMap K n hn γ hγ hsum
    Vojta.degree ((Scheme.Modules.pullback g).obj H) = Nat.cast (R := ℤ) a := by
  intro g
  refine degree_of_reference_germ_power hn hH g a (fun p hp ↦ ⟨⟨0, by omega⟩,
    bb_stalk_fraction hn hγ hsum p hp⟩) ?_
  intro x hx
  change bbSubst K n hn γ (zeroSumCoord K n 0) ∉ x.asHomogeneousIdeal.toIdeal
  rw [bbSubst_coord K n hn γ hsum 0, bbForm_zero]
  exact fun h ↦ hx (x.isPrime.mem_of_pow_mem _ h)

end Degree

end

end AbcDConjecture.Threshold.BinaryCurve
