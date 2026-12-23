/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.MarkedLineSNC
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Data.ENat.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Topology.Compactness.Compact

/-! # Rational functions and section degrees on the projective line

The two coordinate functions are reciprocal. A linear factor in one chart has one simple zero
there and one simple pole at the omitted point. Factoring polynomials gives total order zero
for rational functions; applying this to the ratio of two sections gives the section-degree
formula for the degree relation used by `Vojta.degree`.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization TopologicalSpace
open scoped nonZeroDivisors

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

variable (k : Type) [Field k]

local notation "A" => homogeneousSubmodule (Fin 2) k
local notation "P₁" => Proj A

local instance : IsIntegral P₁ := polynomial_proj_isIntegral k (Fin 2)
local instance : IsLocallyNoetherian P₁ :=
  have : Smooth (projection k 2) := projectiveLine_smooth k
  LocallyOfFiniteType.isLocallyNoetherian (projection k 2)

private abbrev U (i : Fin 2) := referenceChart k 2 i

private theorem variable_mem (i : Fin 2) : X i ∈ A 1 := isHomogeneous_X k i

private def affineCoord (i j : Fin 2) : Γ(P₁, U k i) :=
  Proj.awayToSection A (X i) (HomogeneousLocalization.mk
    ⟨1, ⟨X j, variable_mem k j⟩, ⟨X i, variable_mem k i⟩, Submonoid.mem_powers _⟩)

private def affineConst (i : Fin 2) (a : k) : Γ(P₁, U k i) :=
  Proj.awayToSection A (X i) ((HomogeneousLocalization.fromZeroRingHom A
    (Submonoid.powers (X i))) (algebraMap k (A 0) a))

private theorem chart_polynomial (i j : Fin 2) (h : j ≠ i) :
    ∃ e : Polynomial k ≃+* Γ(P₁, U k i),
      e Polynomial.X = affineCoord k i j ∧ ∀ a, e (Polynomial.C a) = affineConst k i a := by
  let : Unique {l : Fin 2 // l ≠ i} :=
    { default := ⟨j, h⟩
      uniq l := by
        have hi := i.isLt
        have hj := j.isLt
        have hl := l.val.isLt
        have hji : j.val ≠ i.val := fun H => h (Fin.ext H)
        have hli : l.val.val ≠ i.val := fun H => l.property (Fin.ext H)
        apply Subtype.ext
        apply Fin.ext
        change l.val.val = j.val
        omega }
  obtain ⟨e, hc, he⟩ := projective_chart k (Fin 2) i
  let E := (Proj.basicOpenIsoAway A (X i) (variable_mem k i) Nat.one_pos)
    |>.commRingCatIsoToRingEquiv
  let f := MvPolynomial.uniqueAlgEquiv k {l : Fin 2 // l ≠ i}
  refine ⟨f.toRingEquiv.symm.trans (e.trans E), ?_, ?_⟩
  · have H : f (X ⟨j, h⟩) = Polynomial.X := by simp [f]
    change E (e (f.symm Polynomial.X)) = _
    rw [← H, f.symm_apply_apply, he]
    rfl
  · intro a
    change E (e (f.symm (Polynomial.C a))) = _
    rw [show f.symm (Polynomial.C a) = C a from f.symm.commutes a, hc]
    rfl

private theorem mem_chart_iff {i : Fin 2} (x : P₁) :
    x ∈ (U k i).val ↔ X i ∉ x.asHomogeneousIdeal.toIdeal := by
  rw [show (U k i).val = _ from referenceChart_val k 2 i]
  rfl

private theorem shared_generic_mem (i : Fin 2) : genericPoint P₁ ∈ (U k i).val := by
  have h : ((U k i).val : Set P₁).Nonempty := by
    let f := Proj.awayι A (X i) (variable_mem k i) Nat.one_pos
    have hf : f.opensRange = (U k i).val := Proj.opensRange_awayι A _ _ _
    obtain ⟨e, _, _⟩ := projective_chart k (Fin 2) i
    have : IsDomain (Away A (X i)) := Function.Injective.isDomain e.symm e.symm.injective
    have p : PrimeSpectrum (Away A (X i)) := ⊥
    exact ⟨f p, hf ▸ Set.mem_range_self p⟩
  exact ((genericPoint_spec P₁).mem_open_set_iff (U k i).val.isOpen).mpr (by simpa using h)

private def chartGermHom (i : Fin 2) : Γ(P₁, U k i) →+* (P₁).functionField :=
  ((P₁).presheaf.germ (U k i).val (genericPoint P₁) (shared_generic_mem k i)).hom

private theorem stalk_chart_to_fn (i : Fin 2) (x : P₁) (hx : x ∈ (U k i).val)
    (f : Γ(P₁, U k i)) :
    algebraMap ((P₁).presheaf.stalk x) (P₁).functionField ((P₁).presheaf.germ _ x hx f) =
      chartGermHom k i f := by
  let : Nonempty (U k i).val := ⟨⟨x, hx⟩⟩
  exact (P₁).algebraMap_germ_eq_germToFunctionField hx f

private def affineRat (i j : Fin 2) : (P₁).functionField :=
  chartGermHom k i (affineCoord k i j)

private theorem affineRat_mul_rev (i j : Fin 2) : affineRat k i j * affineRat k j i = 1 := by
  let p : ProjectiveSpectrum A := genericPoint P₁
  have hi := (mem_chart_iff k p).mp (shared_generic_mem k i)
  have hj := (mem_chart_iff k p).mp (shared_generic_mem k j)
  let e := Proj.stalkIso' A p
  let R := p.asHomogeneousIdeal.toIdeal
  have : R.IsPrime := p.isPrime
  let ff (l m : Fin 2) : Away A (X l) := HomogeneousLocalization.mk
    ⟨1, ⟨X m, variable_mem k m⟩, ⟨X l, variable_mem k l⟩, Submonoid.mem_powers _⟩
  have eq (l m : Fin 2) (hl : X l ∉ R) :
      (e (affineRat k l m)).val =
        IsLocalization.mk' (Localization.AtPrime R) (X m) (⟨X l, hl⟩ : R.primeCompl) := by
    dsimp only [affineRat, chartGermHom, affineCoord]
    change (e ((P₁).presheaf.germ _ p _ (Proj.awayToSection A (X l) (ff l m)))).val = _
    refine (congrArg val (Proj.stalkIso'_germ A _ p hl _)).trans ?_
    refine (ProjectiveSpectrum.Proj.awayToSection_apply A (X l) (ff l m) ⟨p, hl⟩).trans ?_
    dsimp only [ff]
    rw [val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    rfl
  let S := (ProjectiveSpectrum.Proj.structureSheaf A).presheaf.stalk p
  let a : S := affineRat k i j
  let b : S := affineRat k j i
  change a * b = (1 : S)
  apply e.injective
  apply val_injective
  rw [e.map_mul a b, e.map_one, val_mul, val_one]
  rw [show (e a).val = _ from eq i j hi, show (e b).val = _ from eq j i hj,
    ← IsLocalization.mk'_mul]
  rw [show X j * X i = ((⟨X i, hi⟩ * ⟨X j, hj⟩ : R.primeCompl) : MvPolynomial (Fin 2) k) by
    change X j * X i = X i * X j
    exact mul_comm _ _]
  exact IsLocalization.mk'_self _ _

private theorem affineConst_shared (i j : Fin 2) (a : k) :
    chartGermHom k i (affineConst k i a) = chartGermHom k j (affineConst k j a) := by
  let p : ProjectiveSpectrum A := genericPoint P₁
  let R := p.asHomogeneousIdeal.toIdeal
  have : R.IsPrime := p.isPrime
  let e := Proj.stalkIso' A p
  let c := algebraMap k (A 0) a
  have he (l : Fin 2) :
      (e (chartGermHom k l (affineConst k l a))).val =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.AtPrime R) c.val := by
    have hl := (mem_chart_iff k (genericPoint P₁)).mp (shared_generic_mem k l)
    change (e ((P₁).presheaf.germ _ p _ (Proj.awayToSection A (X l)
      ((HomogeneousLocalization.fromZeroRingHom A (Submonoid.powers (X l))) c)))).val = _
    refine (congrArg val (Proj.stalkIso'_germ A _ p hl _)).trans ?_
    refine (ProjectiveSpectrum.Proj.awayToSection_apply A (X l) _ ⟨p, hl⟩).trans ?_
    have hc : ((HomogeneousLocalization.fromZeroRingHom A (Submonoid.powers (X l))) c).val =
        algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (X l : MvPolynomial (Fin 2) k)) c.val := by
      change algebraMap (Away A (X l)) (Localization.Away (X l : MvPolynomial (Fin 2) k))
        (algebraMap (A 0) (Away A (X l)) c) = _
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (A 0)
        (MvPolynomial (Fin 2) k) (Localization.Away (X l : MvPolynomial (Fin 2) k))]
      rfl
    rw [hc, IsLocalization.map_eq]
    rfl
  apply e.injective
  apply val_injective
  exact (he i).trans (he j).symm

private theorem isUnit_affineCoord_germ (i j : Fin 2) (x : P₁) (hx : x ∈ (U k i).val) :
    IsUnit ((P₁).presheaf.germ _ x hx (affineCoord k i j)) ↔ x ∈ (U k j).val := by
  let p : ProjectiveSpectrum A := x
  let R := p.asHomogeneousIdeal.toIdeal
  have : R.IsPrime := p.isPrime
  let e := Proj.stalkIso' A p
  have hi : X i ∉ R := (mem_chart_iff k x).mp hx
  let s : (ProjectiveSpectrum.Proj.structureSheaf A).presheaf.stalk p :=
    (P₁).presheaf.germ _ x hx (affineCoord k i j)
  have h : (e s).val =
      IsLocalization.mk' (Localization.AtPrime R) (X j) (⟨X i, hi⟩ : R.primeCompl) := by
    dsimp only [s, affineCoord]
    refine (congrArg val (Proj.stalkIso'_germ A _ p hi _)).trans ?_
    refine (ProjectiveSpectrum.Proj.awayToSection_apply A (X i) _ ⟨p, hi⟩).trans ?_
    rw [val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
    rfl
  change IsUnit s ↔ x ∈ (U k j).val
  calc
    IsUnit s ↔ IsUnit (e s) := (isUnit_map_iff e s).symm
    _ ↔ IsUnit (e s).val := (isUnit_iff_isUnit_val A R (e s)).symm
    _ ↔ X j ∉ R := by
      rw [h]
      exact IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime R) R (X j) ⟨X i, hi⟩
    _ ↔ x ∈ (U k j).val := (mem_chart_iff k x).symm

local instance (x : P₁) : Ring.KrullDimLE 1 ((P₁).presheaf.stalk x) :=
  projectiveLine_stalk_krullDimLE k x

private def pointOrder (f : (P₁).functionField) (x : P₁) : ℤ :=
  WithZero.log ((Ring.ordFrac ((P₁).presheaf.stalk x)) f)

private theorem pointOrder_mul {f g : (P₁).functionField} (hf : f ≠ 0) (hg : g ≠ 0)
    (x : P₁) : pointOrder k (f * g) x = pointOrder k f x + pointOrder k g x := by
  simp only [pointOrder, map_mul]
  let o : (P₁).functionField →*₀ WithZero (Multiplicative ℤ) := Ring.ordFrac ((P₁).presheaf.stalk x)
  exact WithZero.log_mul ((map_ne_zero o).mpr hf) ((map_ne_zero o).mpr hg)

private theorem pointOrder_inv (f : (P₁).functionField) (x : P₁) :
    pointOrder k f⁻¹ x = -pointOrder k f x := by
  rw [pointOrder, map_inv₀, WithZero.log_inv]
  rfl

private theorem pointOrder_of_stalk {x : P₁} {s : (P₁).presheaf.stalk x} {n : ℕ}
    (hs : s ≠ 0) (hord : Ring.ord ((P₁).presheaf.stalk x) s = n) :
    pointOrder k (algebraMap ((P₁).presheaf.stalk x) (P₁).functionField s) x = n := by
  rw [pointOrder, Ring.ordFrac_eq_ord,
    Ring.ordMonoidWithZeroHom_eq_coe ((P₁).presheaf.stalk x)
      (mem_nonZeroDivisors_iff_ne_zero.mpr hs) hord] <;> first | rfl | exact hs

private theorem pointOrder_of_unit {x : P₁} {s : (P₁).presheaf.stalk x} (h : IsUnit s) :
    pointOrder k (algebraMap ((P₁).presheaf.stalk x) (P₁).functionField s) x = 0 :=
  pointOrder_of_stalk k h.ne_zero (Ring.ord_of_isUnit h)

private theorem ord_of_parameter {R : Type} [CommRing R] [IsLocalRing R] {s : R}
    (hs : Ideal.span {s} = IsLocalRing.maximalIdeal R) : Ring.ord R s = 1 := by
  change Module.length R (R ⧸ Ideal.span {s}) = 1
  rw [hs]
  exact Module.length_eq_one_iff.mpr
    (isSimpleModule_iff_quot_maximal.mpr ⟨_, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩)

private theorem chart_simple {i : Fin 2} (e : Polynomial k ≃+* Γ(P₁, U k i)) (a : k) :
    ∃ p : P₁, p ∈ (U k i).val ∧ ∀ (x : P₁) (hx : x ∈ (U k i).val),
      let s := (P₁).presheaf.germ (U k i).val x hx (e (Polynomial.X - Polynomial.C a))
      (x = p → Ideal.span {s} = IsLocalRing.maximalIdeal ((P₁).presheaf.stalk x)) ∧
        (x ≠ p → IsUnit s) := by
  let H : IsAffineOpen (U k i).val := (U k i).property
  let f := Polynomial.X - Polynomial.C a
  let J : Ideal Γ(P₁, U k i) := Ideal.span {e f}
  have hM : (Ideal.span {f}).IsMaximal := by
    rw [← Polynomial.ker_evalRingHom]
    exact RingHom.ker_isMaximal_of_surjective _ fun b ↦ ⟨Polynomial.C b, by simp⟩
  have hJ : J.IsMaximal := by
    simpa only [Ideal.map_span, Set.image_singleton] using
      (Ideal.map_isMaximal_of_equiv e (p := Ideal.span {f}))
  let q : PrimeSpectrum Γ(P₁, U k i) := ⟨J, hJ.isPrime⟩
  let p := H.fromSpec q
  have hp : p ∈ ((U k i).val : Set P₁) := H.range_fromSpec ▸ Set.mem_range_self q
  refine ⟨p, hp, fun x hx ↦ ?_⟩
  let m := H.primeIdealOf ⟨x, hx⟩
  let G := ((P₁).presheaf.germ (U k i).val x hx).hom
  let : Algebra Γ(P₁, U k i) ((P₁).presheaf.stalk x) := G.toAlgebra
  have : IsLocalization.AtPrime ((P₁).presheaf.stalk x) m.asIdeal :=
    H.isLocalization_stalk ⟨x, hx⟩
  have hm : H.fromSpec m = x := H.fromSpec_primeIdealOf ⟨x, hx⟩
  change (x = p → Ideal.span {G (e f)} = _) ∧ (x ≠ p → IsUnit (G (e f)))
  constructor
  · intro h
    have eq : m = q := H.fromSpec.isOpenEmbedding.injective (hm.trans h)
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m.asIdeal ((P₁).presheaf.stalk x),
      show algebraMap Γ(P₁, U k i) ((P₁).presheaf.stalk x) = G from rfl, eq]
    change Ideal.span {G (e f)} = J.map G
    dsimp only [J]
    rw [Ideal.map_span, Set.image_singleton]
  · intro h
    apply (IsLocalization.AtPrime.isUnit_to_map_iff ((P₁).presheaf.stalk x) m.asIdeal (e f)).mpr
    intro hz
    have le : J ≤ m.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)
    have eq : m = q := PrimeSpectrum.ext (hJ.eq_of_le m.isPrime.ne_top le).symm
    exact h (hm.symm.trans (congrArg H.fromSpec eq))

private theorem chartGerm_injective (i : Fin 2) : Function.Injective (chartGermHom k i) := by
  let : Nonempty (U k i).val := ⟨⟨genericPoint P₁, shared_generic_mem k i⟩⟩
  have : IsFractionRing Γ(P₁, U k i) (P₁).functionField :=
    functionField_isFractionRing_of_isAffineOpen P₁ (U k i).val (U k i).property
  exact IsFractionRing.injective _ _

private theorem chart_compl (e : Polynomial k ≃+* Γ(P₁, U k 0))
    (he : e Polynomial.X = affineCoord k 0 1) :
    ∃ (p : P₁) (hp : p ∈ (U k 0).val),
      (∀ x : P₁, x ∉ (U k 1).val ↔ x = p) ∧
      Ideal.span {(P₁).presheaf.germ (U k 0).val p hp (affineCoord k 0 1)} =
        IsLocalRing.maximalIdeal ((P₁).presheaf.stalk p) := by
  obtain ⟨p, hp, hm⟩ := chart_simple k e 0
  simp only [map_zero, sub_zero, he] at hm
  have hpm := (hm p hp).1 rfl
  refine ⟨p, hp, ?_, hpm⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := exists_mem_referenceChart k 2 x
    have hx₀ : x ∈ (U k 0).val := by
      fin_cases i
      · exact hi
      · exact False.elim (hx hi)
    exact Classical.byContradiction fun h ↦ hx
      ((isUnit_affineCoord_germ k 0 1 x hx₀).mp ((hm x hx₀).2 h))
  · intro heq hu
    subst x
    have h := (isUnit_affineCoord_germ k 0 1 p hp).mpr hu
    rw [Ideal.span_singleton_eq_top.mpr h] at hpm
    have hM : (IsLocalRing.maximalIdeal ((P₁).presheaf.stalk p)).IsMaximal := inferInstance
    exact hM.ne_top hpm.symm

private theorem order_factor (e₀ : Polynomial k ≃+* Γ(P₁, U k 0))
    (e₁ : Polynomial k ≃+* Γ(P₁, U k 1))
    (hx₀ : e₀ Polynomial.X = affineCoord k 0 1)
    (hx₁ : e₁ Polynomial.X = affineCoord k 1 0)
    (hc₁ : ∀ a, e₁ (Polynomial.C a) = affineConst k 1 a) (a : k) :
    let f := chartGermHom k 1 (e₁ (Polynomial.X - Polynomial.C a))
    (Function.support (pointOrder k f)).Finite ∧ ∑ᶠ x, pointOrder k f x = 0 := by
  classical
  let f := chartGermHom k 1 (e₁ (Polynomial.X - Polynomial.C a))
  change (Function.support (pointOrder k f)).Finite ∧ ∑ᶠ x, pointOrder k f x = 0
  have hf : f ≠ 0 := by
    dsimp only [f]
    rw [map_ne_zero_iff _ (chartGerm_injective k 1), map_ne_zero_iff _ e₁.injective]
    exact sub_ne_zero.mpr (Polynomial.X_ne_C a)
  obtain ⟨p, hp, hm⟩ := chart_simple k e₁ a
  obtain ⟨q, hq, hq₁, hqm⟩ := chart_compl k e₀ hx₀
  have hpq : p ≠ q := fun he ↦ (hq₁ q).2 rfl (he ▸ hp)
  have hinside (x : P₁) (hx : x ∈ (U k 1).val) :
      pointOrder k f x = if x = p then 1 else 0 := by
    let s := (P₁).presheaf.germ (U k 1).val x hx (e₁ (Polynomial.X - Polynomial.C a))
    have hsf : algebraMap ((P₁).presheaf.stalk x) (P₁).functionField s = f :=
      stalk_chart_to_fn k 1 x hx _
    have hs : s ≠ 0 := fun h ↦ hf (hsf.symm.trans (h ▸ map_zero _))
    by_cases h : x = p
    · rw [ite_eq_left h, ← hsf]
      exact pointOrder_of_stalk k hs (ord_of_parameter ((hm x hx).1 h))
    · rw [ite_eq_right h, ← hsf]
      exact pointOrder_of_unit k ((hm x hx).2 h)
  have houtside : pointOrder k f q = -1 := by
    let g := affineRat k 0 1
    let t := (P₁).presheaf.germ (U k 0).val q hq (affineCoord k 0 1)
    have ht : algebraMap ((P₁).presheaf.stalk q) (P₁).functionField t = g :=
      stalk_chart_to_fn k 0 q hq _
    have hg : g ≠ 0 := by
      intro h
      have eq := affineRat_mul_rev k 0 1
      change g * affineRat k 1 0 = 1 at eq
      rw [h, zero_mul] at eq
      exact zero_ne_one eq
    have htg : pointOrder k g q = 1 := by
      rw [← ht]
      exact pointOrder_of_stalk k (fun h ↦ hg (ht.symm.trans (h ▸ map_zero _)))
        (ord_of_parameter hqm)
    let s := (P₁).presheaf.germ (U k 0).val q hq
      (1 - affineConst k 0 a * affineCoord k 0 1)
    have hs : IsUnit s := by
      change IsUnit (((P₁).presheaf.germ (U k 0).val q hq).hom
        (1 - affineConst k 0 a * affineCoord k 0 1))
      rw [map_sub, map_one, map_mul]
      apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
      apply (IsLocalRing.mem_maximalIdeal _).mp
      apply Ideal.mul_mem_left
      rw [← hqm]
      exact Ideal.subset_span (Set.mem_singleton t)
    have hsg : algebraMap ((P₁).presheaf.stalk q) (P₁).functionField s = f * g := by
      dsimp only [f]
      rw [show algebraMap ((P₁).presheaf.stalk q) (P₁).functionField s = _ from
        stalk_chart_to_fn k 0 q hq _, map_sub, map_sub, map_one, map_mul, map_sub,
        hx₁, hc₁, affineConst_shared k 0 1 a]
      rw [sub_mul]
      let c := chartGermHom k 1 (affineConst k 1 a)
      change 1 - c * g = affineRat k 1 0 * affineRat k 0 1 - c * g
      rw [affineRat_mul_rev k 1 0]
    have h := pointOrder_of_unit k hs
    rw [hsg, pointOrder_mul k hf hg, htg] at h
    omega
  have hsupport : Function.support (pointOrder k f) ⊆ ({p, q} : Set P₁) := by
    intro x hx
    by_contra hh
    have hxp : x ≠ p := fun he ↦ hh (by simp [he])
    have hxq : x ≠ q := fun he ↦ hh (by simp [he])
    exact hx (by rw [hinside x (not_not.mp (fun h ↦ hxq ((hq₁ x).mp h))), ite_eq_right hxp])
  have hsupport' : Function.support (pointOrder k f) ⊆ ↑({p, q} : Finset P₁) := by
    simpa using hsupport
  refine ⟨(Finset.finite_toSet _).subset hsupport', ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupport',
    Finset.sum_insert (by simpa using hpq), Finset.sum_singleton, hinside p hp,
    ite_eq_left rfl, houtside, add_neg_cancel]

private def Balanced (f : (P₁).functionField) : Prop :=
  (pointOrder k f).HasFiniteSupport ∧ ∑ᶠ x, pointOrder k f x = 0

private theorem balanced_of_zero_order {f : (P₁).functionField} (h : ∀ x, pointOrder k f x = 0) :
    Balanced k f := by
  have he : pointOrder k f = 0 := funext h
  simp [Balanced, he, Function.hasFiniteSupport_fun_zero]

private theorem balanced_one : Balanced k 1 :=
  balanced_of_zero_order k (by simp [pointOrder])

private theorem balanced_mul {f g : (P₁).functionField} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : Balanced k f) (h' : Balanced k g) : Balanced k (f * g) := by
  have he : pointOrder k (f * g) = fun x ↦ pointOrder k f x + pointOrder k g x :=
    funext (pointOrder_mul k hf hg)
  unfold Balanced at h h' ⊢
  rw [he, finsum_add_distrib h.1 h'.1, h.2, h'.2, zero_add]
  exact ⟨Function.HasFiniteSupport.fun_add h.1 h'.1, rfl⟩

private theorem balanced_inv {f : (P₁).functionField} (h : Balanced k f) : Balanced k f⁻¹ := by
  have he : pointOrder k f⁻¹ = fun x ↦ -pointOrder k f x := funext (pointOrder_inv k f)
  unfold Balanced at h ⊢
  rw [he, finsum_neg_distrib, h.2, neg_zero]
  exact ⟨Function.HasFiniteSupport.fun_neg h.1, rfl⟩

private theorem balanced_poly [IsAlgClosed k] (e₀ : Polynomial k ≃+* Γ(P₁, U k 0))
    (e₁ : Polynomial k ≃+* Γ(P₁, U k 1))
    (hx₀ : e₀ Polynomial.X = affineCoord k 0 1)
    (hx₁ : e₁ Polynomial.X = affineCoord k 1 0)
    (hc₀ : ∀ a, e₀ (Polynomial.C a) = affineConst k 0 a)
    (hc₁ : ∀ a, e₁ (Polynomial.C a) = affineConst k 1 a)
    (P : Polynomial k) (hn : P ≠ 0) : Balanced k (chartGermHom k 1 (e₁ P)) := by
  let F := (chartGermHom k 1).comp e₁.toRingHom
  have hF : Function.Injective F := (chartGerm_injective k 1).comp e₁.injective
  change Balanced k (F P)
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits P)
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  have hc : Balanced k (F (Polynomial.C P.leadingCoeff)) := by
    apply balanced_of_zero_order k
    intro x
    obtain ⟨i, hi⟩ := exists_mem_referenceChart k 2 x
    fin_cases i
    · have eq : F (Polynomial.C P.leadingCoeff) =
          chartGermHom k 0 (e₀ (Polynomial.C P.leadingCoeff)) := by
        change chartGermHom k 1 (e₁ (Polynomial.C P.leadingCoeff)) = _
        rw [hc₁, hc₀, affineConst_shared k 1 0]
      rw [eq, ← stalk_chart_to_fn k 0 x hi]
      exact pointOrder_of_unit k (((isUnit_iff_ne_zero.mpr hl).map Polynomial.C).map e₀ |>.map
        ((P₁).presheaf.germ (U k 0).val x hi).hom)
    · change pointOrder k (chartGermHom k 1 (e₁ (Polynomial.C P.leadingCoeff))) x = 0
      rw [← stalk_chart_to_fn k 1 x hi]
      exact pointOrder_of_unit k (((isUnit_iff_ne_zero.mpr hl).map Polynomial.C).map e₁ |>.map
        ((P₁).presheaf.germ (U k 1).val x hi).hom)
  have hfactor (b : k) : F (Polynomial.X - Polynomial.C b) ≠ 0 :=
    (map_ne_zero_iff _ hF).mpr (sub_ne_zero.mpr (Polynomial.X_ne_C b))
  have hprod (s : Multiset k) :
      F (s.map (fun b ↦ Polynomial.X - Polynomial.C b)).prod ≠ 0 ∧
      Balanced k (F (s.map (fun b ↦ Polynomial.X - Polynomial.C b)).prod) := by
    induction s using Multiset.induction_on with
    | empty => simpa only [Multiset.map_zero, Multiset.prod_zero, map_one] using
        ⟨one_ne_zero (α := (P₁).functionField), balanced_one k⟩
    | cons b s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      exact ⟨mul_ne_zero (hfactor b) ih.1, balanced_mul k (hfactor b) ih.1
        (order_factor k e₀ e₁ hx₀ hx₁ hc₁ b) ih.2⟩
  have hC : F (Polynomial.C P.leadingCoeff) ≠ 0 :=
    (map_ne_zero_iff _ hF).mpr ((map_ne_zero_iff _ Polynomial.C_injective).mpr hl)
  rw [hm, map_mul]
  exact balanced_mul k hC (hprod m).1 hc (hprod m).2

/-- Every nonzero rational function on the projective line has total order zero. -/
private theorem rational_balanced [IsAlgClosed k] (f : (P₁).functionField) (hf : f ≠ 0) :
    Balanced k f := by
  obtain ⟨e₀, hx₀, hc₀⟩ := chart_polynomial k 0 1 (by decide)
  obtain ⟨e₁, hx₁, hc₁⟩ := chart_polynomial k 1 0 (by decide)
  let : Nonempty (U k 1).val := ⟨⟨genericPoint P₁, shared_generic_mem k 1⟩⟩
  have : IsFractionRing Γ(P₁, U k 1) (P₁).functionField :=
    functionField_isFractionRing_of_isAffineOpen P₁ (U k 1).val (U k 1).property
  obtain ⟨a, b, hb, hh⟩ := IsFractionRing.div_surjective Γ(P₁, U k 1) f
  change chartGermHom k 1 a / chartGermHom k 1 b = f at hh
  have ha : chartGermHom k 1 a ≠ 0 := by
    intro h
    rw [h, zero_div] at hh
    exact hf hh.symm
  have hb' : chartGermHom k 1 b ≠ 0 := (map_ne_zero_iff _ (chartGerm_injective k 1)).mpr
    (nonZeroDivisors.ne_zero hb)
  have ha' : e₁.symm a ≠ 0 := by
    intro h
    apply ha
    rw [← e₁.apply_symm_apply a, h, map_zero, map_zero]
  have hbb : e₁.symm b ≠ 0 := by
    intro h
    apply hb'
    rw [← e₁.apply_symm_apply b, h, map_zero, map_zero]
  have hbal (r : Γ(P₁, U k 1)) (hr : e₁.symm r ≠ 0) : Balanced k (chartGermHom k 1 r) := by
    simpa only [e₁.apply_symm_apply] using balanced_poly k e₀ e₁ hx₀ hx₁ hc₀ hc₁ _ hr
  rw [← hh, div_eq_mul_inv]
  exact balanced_mul k ha (inv_ne_zero hb') (hbal a ha') (balanced_inv k (hbal b hbb))

open AbcDConjecture.AlgebraicGeometry.Scheme (Raw Line)
open AbcDConjecture.Transcendence.LineBundle
open Vojta.Comparison

private theorem regular_generic_value (x : P₁) {s : Raw P₁}
    (hs : AbcDConjecture.AlgebraicGeometry.Scheme.RegAt P₁ x s) :
    algebraMap ((P₁).presheaf.stalk x) (P₁).functionField (s x) = s (genericPoint P₁) := by
  obtain ⟨W, hx, a, ha⟩ := hs
  let : Nonempty W := ⟨⟨x, hx⟩⟩
  have hη : genericPoint P₁ ∈ W := ((genericPoint_spec P₁).mem_open_set_iff W.isOpen).mpr
    (by simpa using (show (W : Set P₁).Nonempty from ⟨x, hx⟩))
  rw [ha x hx, ha _ hη]
  exact (P₁).algebraMap_germ_eq_germToFunctionField hx _

private theorem regular_line_frame (L : Line P₁) (x : P₁) :
    ∃ c : (P₁).functionField, c ≠ 0 ∧ ∀ s : Raw P₁, L.RegAt x s →
      algebraMap ((P₁).presheaf.stalk x) (P₁).functionField (s x) = c * s (genericPoint P₁) := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  let η := genericPoint P₁
  have hn (y : P₁) : IsUnit (u.val y) := u.isUnit.map (Pi.evalRingHom _ y)
  let m := algebraMap ((P₁).presheaf.stalk x) (P₁).functionField
  refine ⟨m (u.val x) / u.val η, div_ne_zero ((hn x).map m).ne_zero (hn η).ne_zero,
    fun s hs ↦ ?_⟩
  let r : Raw P₁ := ↑(u⁻¹) * s
  have hr := (hu.frame_iff').mp hs
  have hmul : u.val * r = s := u.mul_inv_cancel_left s
  calc
    m (s x) = m (u.val x) * m (r x) := by
      rw [← congrFun hmul x]
      exact map_mul m _ _
    _ = m (u.val x) * r η := by rw [regular_generic_value k x hr]
    _ = m (u.val x) / u.val η * s η := by
      rw [← congrFun hmul η]
      change m (u.val x) * r η = m (u.val x) / u.val η * (u.val η * r η)
      rw [← mul_assoc, div_mul_cancel₀ _ (hn η).ne_zero]

private theorem raw_ne_zero_everywhere {L : Line P₁} {s : Raw P₁} (hs : L.Reg s) (h : s ≠ 0)
    (x : P₁) : s x ≠ 0 := by
  intro hx
  obtain ⟨c, hc, hcx⟩ := regular_line_frame k L x
  have hη : s (genericPoint P₁) = 0 := by
    have hh := hcx s (hs x)
    rw [hx, map_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hc
  apply h
  funext y
  obtain ⟨d, -, hdy⟩ := regular_line_frame k L y
  apply IsFractionRing.injective ((P₁).presheaf.stalk y) (P₁).functionField
  rw [hdy s (hs y), hη, mul_zero, Pi.zero_apply, map_zero]

private def rawOrder (s : Raw P₁) (x : P₁) : ℤ :=
  (Ring.ord ((P₁).presheaf.stalk x) (s x)).toNat

private theorem pointOrder_eq_rawOrder (s : Raw P₁) (x : P₁) (hs : s x ≠ 0) :
    pointOrder k (algebraMap ((P₁).presheaf.stalk x) (P₁).functionField (s x)) x = rawOrder k s x :=
  pointOrder_of_stalk k hs (ENat.natCast_toNat
    (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr hs))).symm

private theorem rawFinite [IsAlgClosed k] {L : Line P₁} {s : Raw P₁}
    (hs : L.Reg s) (hn : s ≠ 0) : (rawOrder k s).HasFiniteSupport := by
  classical
  have hlocal (x : P₁) : ∃ (W : (P₁).Opens) (f : (P₁).functionField),
      x ∈ W ∧ f ≠ 0 ∧ ∀ y ∈ W, pointOrder k f y = rawOrder k s y := by
    obtain ⟨u, hu⟩ := L.exists_frame' x
    let r : Raw P₁ := ↑(u⁻¹) * s
    have hr := (hu.frame_iff').mp (hs x)
    obtain ⟨W, hx, a, ha⟩ := hr
    let : Nonempty W := ⟨⟨x, hx⟩⟩
    let f := (P₁).germToFunctionField W a
    have hu' (y : P₁) : IsUnit (u.val y) := u.isUnit.map (Pi.evalRingHom _ y)
    have hs' (y : P₁) : s y ≠ 0 := raw_ne_zero_everywhere k hs hn y
    have hm : u.val * r = s := u.mul_inv_cancel_left s
    have hr' (y : P₁) : r y ≠ 0 := by
      intro he
      apply hs' y
      rw [← congrFun hm y, Pi.mul_apply, he, mul_zero]
    have he (y : P₁) (hy : y ∈ W) :
        algebraMap ((P₁).presheaf.stalk y) (P₁).functionField (r y) = f := by
      rw [show r y = _ from ha y hy]
      exact (P₁).algebraMap_germ_eq_germToFunctionField hy a
    refine ⟨W, f, hx, ?_, fun y hy ↦ ?_⟩
    · rw [← he x hx]
      have hinj := IsFractionRing.injective ((P₁).presheaf.stalk x) (P₁).functionField
      exact (map_ne_zero_iff _ hinj).mpr (hr' x)
    · rw [← he y hy, pointOrder_eq_rawOrder k r y (hr' y)]
      unfold rawOrder
      rw [← congrFun hm y, Pi.mul_apply, Ring.ord_mul_of_isUnit_left (hu' y)]
  choose W f hx hnF hf using hlocal
  let : AbcDConjecture.AlgebraicGeometry.IsProjective (projection k 2) :=
    (projective_iff (projection k 2)).mp (model_projective k 2)
  have : IsProper (projection k 2) := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper _
  have : CompactSpace P₁ := QuasiCompact.compactSpace_of_compactSpace (projection k 2)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (W i : Set P₁))
    (fun i ↦ (W i).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine (Set.Finite.biUnion T.finite_toSet
    (fun i _ ↦ (rational_balanced k (f i) (hnF i)).1)).subset ?_
  intro y hy
  obtain ⟨x, hxt, hw⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, fun h ↦ hy ((hf x y hw).symm.trans h)⟩

private theorem rawOrders_eq [IsAlgClosed k] {L : Line P₁} {s t : Raw P₁}
    (hs : L.Reg s) (ht : L.Reg t) (hs₀ : s ≠ 0) (ht₀ : t ≠ 0) :
    ∑ᶠ x, rawOrder k s x = ∑ᶠ x, rawOrder k t x := by
  let η := genericPoint P₁
  let f : (P₁).functionField := t η / s η
  have hs' := raw_ne_zero_everywhere k hs hs₀
  have ht' := raw_ne_zero_everywhere k ht ht₀
  have hf : f ≠ 0 := div_ne_zero (ht' η) (hs' η)
  have he : rawOrder k t = fun x ↦ pointOrder k f x + rawOrder k s x := by
    funext x
    obtain ⟨c, hc, hcx⟩ := regular_line_frame k L x
    let m := algebraMap ((P₁).presheaf.stalk x) (P₁).functionField
    have eq : m (t x) = f * m (s x) := by
      rw [hcx t (ht x), hcx s (hs x)]
      change c * t η = (t η / s η) * (c * s η)
      rw [mul_left_comm, div_mul_cancel₀ _ (hs' η)]
    rw [← pointOrder_eq_rawOrder k t x (ht' x), eq, pointOrder_mul k hf
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hs' x)),
      pointOrder_eq_rawOrder k s x (hs' x)]
  have hbal := rational_balanced k f hf
  conv_lhs => rw [← zero_add (∑ᶠ x, rawOrder k s x), ← hbal.2,
    ← finsum_add_distrib hbal.1 (rawFinite k hs hs₀), ← he]

private theorem finsum_natCast {α : Type} (g : α → ℕ) (hg : g.HasFiniteSupport) :
    (↑(∑ᶠ x, g x) : ℤ) = ∑ᶠ x, (g x : ℤ) := by
  have hcast : Function.support (fun x ↦ (g x : ℤ)) ⊆ ↑hg.toFinset := by
    intro x hx
    exact (Set.Finite.mem_toFinset hg).mpr (fun h ↦ hx (by simp [h]))
  rw [finsum_eq_sum _ hg, finsum_eq_sum_of_support_subset _ hcast, Nat.cast_sum]

private theorem mult_eq_ord {L : Line P₁} {M : (P₁).Modules}
    (e : M ≅ Vojta.Geometry.Bridge.sheaf L) (s : Γ(M, ⊤)) (x : P₁) :
    Vojta.mult M s x = Ring.ord ((P₁).presheaf.stalk x) (raw e s x) := by
  unfold Vojta.mult Ring.ord
  refine (Submodule.Quotient.equiv _ _ (coord e x) ?_).length_eq
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, raw_coord e s x trivial]

private theorem cast_zeros [IsAlgClosed k] {L : Line P₁} {M : (P₁).Modules}
    (e : M ≅ Vojta.Geometry.Bridge.sheaf L) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    (Vojta.zeros M s : ℤ) = ∑ᶠ x, rawOrder k (raw e s) x := by
  rw [Vojta.zeros, show (fun x ↦ (Vojta.mult M s x).toNat) =
    (fun x ↦ (Ring.ord ((P₁).presheaf.stalk x) (raw e s x)).toNat) from
      funext fun x ↦ congrArg ENat.toNat (mult_eq_ord k e s x)]
  apply finsum_natCast
  apply (rawFinite k (raw_reg e s) ((raw_ne_zero e s).mpr hs)).subset
  intro x hx he
  exact hx (Int.ofNat_eq_zero.mp he)

private theorem zeros_eq [IsAlgClosed k] {M : (P₁).Modules} (hM : Vojta.IsLine M)
    (s t : Γ(M, ⊤)) (hs : s ≠ 0) (ht : t ≠ 0) :
    (Vojta.zeros M s : ℤ) = Vojta.zeros M t := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp hM
  rw [cast_zeros k e s hs, cast_zeros k e t ht]
  exact rawOrders_eq k (raw_reg e s) (raw_reg e t) ((raw_ne_zero e s).mpr hs)
    ((raw_ne_zero e t).mpr ht)

private theorem tensor_section_order [IsAlgClosed k] {M N : (P₁).Modules}
    (hM : Vojta.IsLine M) (hN : Vojta.IsLine N) (s : Γ(M, ⊤)) (t : Γ(N, ⊤))
    (hs : s ≠ 0) (ht : t ≠ 0) : ∃ u : Γ(Vojta.tensor M N, ⊤), u ≠ 0 ∧
      (Vojta.zeros (Vojta.tensor M N) u : ℤ) = Vojta.zeros M s + Vojta.zeros N t := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp hM
  obtain ⟨K, ⟨d⟩⟩ := isLine_iff_exists_representation.mp hN
  obtain ⟨b⟩ := (Represents.mul (L := L) (K := K) ⟨e⟩ ⟨d⟩)
  have hs' := (raw_ne_zero e s).mpr hs
  have ht' := (raw_ne_zero d t).mpr ht
  have hr : (L * K).Reg (raw e s * raw d t) := fun x ↦ (raw_reg e s x).mul (raw_reg d t x)
  obtain ⟨u, hu⟩ := lift_global b hr
  have hu₀ : u ≠ 0 := by
    apply (raw_ne_zero b u).mp
    rw [hu]
    intro he
    let x := genericPoint P₁
    exact mul_ne_zero (raw_ne_zero_everywhere k (raw_reg e s) hs' x)
      (raw_ne_zero_everywhere k (raw_reg d t) ht' x) (congrFun he x)
  refine ⟨u, hu₀, ?_⟩
  rw [cast_zeros k b u hu₀, cast_zeros k e s hs, cast_zeros k d t ht]
  rw [hu, ← finsum_add_distrib (rawFinite k (raw_reg e s) hs') (rawFinite k (raw_reg d t) ht')]
  apply finsum_congr
  intro x
  have hn₁ := raw_ne_zero_everywhere k (raw_reg e s) hs' x
  have hn₂ := raw_ne_zero_everywhere k (raw_reg d t) ht' x
  rw [← pointOrder_eq_rawOrder k (raw e s * raw d t) x (mul_ne_zero hn₁ hn₂),
    ← pointOrder_eq_rawOrder k (raw e s) x hn₁, ← pointOrder_eq_rawOrder k (raw d t) x hn₂,
    Pi.mul_apply, map_mul]
  exact pointOrder_mul k
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn₁)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hn₂) x

/-- On the projective line the degree of a line with a nonzero section is its zero count. -/
public theorem projectiveLine_degree_section [IsAlgClosed k]
    (M : (P₁).Modules) (hM : Vojta.IsLine M) (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    Vojta.degree M = Vojta.zeros M s := by
  let N := SheafOfModules.unit (P₁).ringCatSheaf
  have hN := (represents_unit P₁).line
  obtain ⟨e⟩ := represents_unit P₁
  obtain ⟨t, ht⟩ := lift_global e (show (1 : Line P₁).Reg (1 : Raw P₁) from
    fun x ↦ regAt_one _ _)
  have ht₀ : t ≠ 0 := (raw_ne_zero e t).mp (by
    rw [ht]
    intro h
    exact one_ne_zero (congrFun h (genericPoint P₁)))
  obtain ⟨u, hu, h⟩ := tensor_section_order k hM hN s t hs ht₀
  have hex : ∃ d, Vojta.IsDegree M d :=
    ⟨Vojta.zeros M s, N, hN, u, t, hu, ht₀, by rw [h, add_sub_cancel_right]⟩
  have hd : Vojta.IsDegree M (Vojta.degree M) := Classical.epsilon_spec hex
  obtain ⟨K, hK, u, v, hu, hv, he⟩ := hd
  obtain ⟨w, hw, h⟩ := tensor_section_order k hM hK s v hs hv
  obtain ⟨L, hL⟩ := isLine_iff_exists_representation.mp hM
  obtain ⟨L', hL'⟩ := isLine_iff_exists_representation.mp hK
  rw [he, zeros_eq k (hL.mul hL').line u w hu hw, h, add_sub_cancel_right]

end

end AbcDConjecture.Threshold
