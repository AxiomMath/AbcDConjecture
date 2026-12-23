/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import Mathlib.FieldTheory.RatFunc.Basic
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The rational function field of the extremal four-term cubic -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open AbcDConjecture.Transcendence (qbar)
open MvPolynomial (X)

namespace AbcDConjecture.Plane

open MonomialOrder

noncomputable section

private abbrev T := RatFunc qbar
private abbrev P := Polynomial qbar

private def equation : Poly := (1 + X 0 + X 1) ^ 3 - 27 * X 0 * X 1

private def t : T := algebraMap P T Polynomial.X
private def x : T := -t ^ 3
private def y : T := -(1 - t) ^ 3
private def w : T := (1 + x + y) / 3

private theorem parametrization {F : Type*} [CommRing F] (u : F) :
    (1 + (-(u ^ 3)) + (-(1 - u) ^ 3)) ^ 3 - 27 * (-(u ^ 3)) * (-(1 - u) ^ 3) = 0 := by
  ring

private theorem inverse_formula : t = (w - x) / (1 - w) := by
  have hw : w = t * (1 - t) := by
    dsimp [w, x, y]
    ring
  have hn : 1 - w ≠ 0 := by
    rw [hw, t, ← map_one (algebraMap P T), ← map_sub, ← map_mul, ← map_sub]
    intro h
    have hp := (IsFractionRing.injective P T) (h.trans (map_zero _).symm)
    simpa using congrArg (Polynomial.eval (0 : qbar)) hp
  apply (eq_div_iff hn).2
  rw [hw, x]
  ring

private theorem cubic_monic_degree {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    ((1 + Polynomial.C a + Polynomial.X) ^ 3 -
      27 * Polynomial.C a * Polynomial.X).IsMonicOfDegree 3 := by
  let p : Polynomial R := 1 + Polynomial.C a + Polynomial.X
  let q : Polynomial R := 27 * Polynomial.C a * Polynomial.X
  have hp : p.IsMonicOfDegree 1 := by
    rw [show p = Polynomial.X + Polynomial.C (1 + a) by simp [p, add_comm]]
    exact Polynomial.isMonicOfDegree_X_add_one _
  have hq : q.degree < 3 := by
    have hq' : q.natDegree ≤ 1 := by
      calc
        q.natDegree ≤ ((27 : Polynomial R) * Polynomial.C a).natDegree +
            (Polynomial.X : Polynomial R).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 := by
          rw [← Polynomial.C_ofNat, Polynomial.natDegree_X]
          have h := Polynomial.natDegree_mul_le (p := Polynomial.C (27 : R)) (q := Polynomial.C a)
          simpa only [Polynomial.natDegree_C, zero_add, zero_le] using Nat.add_le_add_right h 1
    exact (Polynomial.degree_le_of_natDegree_le hq').trans_lt (by decide)
  have hpow : (p ^ 3).IsMonicOfDegree 3 := hp.pow 3
  have hd : (p ^ 3).degree = 3 := by
    rw [Polynomial.degree_eq_natDegree hpow.2.ne_zero, hpow.1]
    rfl
  exact ⟨by
    have hd' := Polynomial.degree_sub_eq_left_of_degree_lt (hq.trans_eq hd.symm)
    rw [hd] at hd'
    exact Polynomial.natDegree_eq_of_degree_eq_some hd',
    hpow.2.sub_of_left (hq.trans_eq hd.symm)⟩

private def inY : Poly ≃ₐ[qbar] Polynomial P :=
  ((MvPolynomial.renameEquiv qbar (Equiv.swap (0 : Fin 2) 1)).trans
    (MvPolynomial.finSuccEquiv qbar 1)).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv qbar (Fin 1)))

private theorem inY_X₀ : inY (X 0) = Polynomial.C Polynomial.X := by
  simp only [inY, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Polynomial.coe_mapAlgEquiv]
  rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
  simp

private theorem inY_X₁ : inY (X 1) = Polynomial.X := by
  simp [inY, MvPolynomial.finSuccEquiv_X_zero]

private theorem inY_eq : inY equation =
    (1 + Polynomial.C Polynomial.X + Polynomial.X) ^ 3 -
      27 * Polynomial.C Polynomial.X * Polynomial.X := by
  simp [equation, inY_X₀, inY_X₁, map_ofNat]

private theorem t_cube_eisenstein : Irreducible
    ((Polynomial.X : Polynomial P) ^ 3 + Polynomial.C Polynomial.X) := by
  let f : Polynomial P := Polynomial.X ^ 3 + Polynomial.C Polynomial.X
  have hm : f.Monic := Polynomial.monic_X_pow_add_C Polynomial.X (by decide : 3 ≠ 0)
  have hd : f.degree = 3 := by
    rw [show f = Polynomial.X ^ 3 - Polynomial.C (-Polynomial.X) by simp [f]]
    exact Polynomial.degree_X_pow_sub_C (by decide) _
  let I : Ideal P := Ideal.span {Polynomial.X}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime Polynomial.prime_X
  have hx : (Polynomial.X : P) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hc0 : f.coeff 0 = Polynomial.X := by simp [f, Polynomial.coeff_X_pow]
  apply Polynomial.irreducible_of_eisenstein_criterion hI _ _ _ _ hm.isPrimitive
  · rw [hm.leadingCoeff]
    exact fun h => hI.ne_top (Ideal.eq_top_of_isUnit_mem I h isUnit_one)
  · intro n hn
    rw [hd] at hn
    have hn' : n < 3 := by exact_mod_cast hn
    interval_cases n
    · rwa [hc0]
    · simp [f, Polynomial.coeff_X_pow]
    · simp [f, Polynomial.coeff_X_pow]
  · rw [hd]; decide
  · rw [hc0]
    change (Polynomial.X : P) ∉ Ideal.span {Polynomial.X} ^ 2
    rw [pow_two, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
    intro h
    have hle := Polynomial.natDegree_le_of_dvd h (Polynomial.X_ne_zero (R := qbar))
    simp at hle

private theorem x_aeval_injective : Function.Injective (Polynomial.aeval (R := qbar) x) := by
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  let u : P := -Polynomial.X ^ 3
  have hxu : algebraMap P T u = x := by simp [u, x, t]
  rw [← hxu] at hp
  change Polynomial.aeval ((IsScalarTower.toAlgHom qbar P T) u) p = 0 at hp
  rw [Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom qbar P T),
    ← Polynomial.comp_eq_aeval] at hp
  have hz : p.comp u = 0 := (IsFractionRing.injective P T) (hp.trans (map_zero _).symm)
  by_contra hp0
  have hu : 0 < u.degree := by simp [u]
  have hnd : (p.comp u).degree ≠ ⊥ := by
    rw [Polynomial.degree_comp hu]
    exact WithBot.mul_ne_bot (by simpa using hp0) (ne_bot_of_gt hu)
  exact hnd (by rw [hz, Polynomial.degree_zero])

/-- The copy of `K(x)` in `K(t)` obtained by extending substitution at `x` to fractions. -/
private def baseMap : T →ₐ[qbar] T := IsFractionRing.liftAlgHom x_aeval_injective

private abbrev E := baseMap.fieldRange

private def coeffMap : P →+* E :=
  baseMap.equivFieldRange.toRingHom.comp (algebraMap P T)

private theorem coeffMap_injective : Function.Injective coeffMap :=
  baseMap.equivFieldRange.injective.comp (IsFractionRing.injective P T)

private theorem coeffMap_apply (p : P) :
    algebraMap E T (coeffMap p) = Polynomial.aeval x p := by
  change baseMap (algebraMap P T p) = _
  exact IsFractionRing.lift_algebraMap x_aeval_injective p

private theorem x_mem_base : x ∈ E := by
  have h : algebraMap E T (coeffMap Polynomial.X) = x := by rw [coeffMap_apply, Polynomial.aeval_X]
  rw [← h]
  exact (coeffMap Polynomial.X).property

private theorem t_mem_of_xy (L : Subfield T) (hx : x ∈ L) (hy : y ∈ L) : t ∈ L := by
  have h3 : (3 : T) ∈ L := by
    convert L.add_mem (L.add_mem L.one_mem L.one_mem) L.one_mem using 1
    norm_num
  have hw : w ∈ L := L.div_mem (L.add_mem (L.add_mem L.one_mem hx) hy) h3
  rw [inverse_formula]
  exact L.div_mem (L.sub_mem hw hx) (L.sub_mem L.one_mem hw)

private theorem t_minpoly : (minpoly E t).natDegree = 3 := by
  let f : Polynomial P := Polynomial.X ^ 3 + Polynomial.C Polynomial.X
  have hf : f.Monic := Polynomial.monic_X_pow_add_C _ (by decide : 3 ≠ 0)
  have hi : Irreducible (f.map (algebraMap P T)) :=
    (hf.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := T)).mp t_cube_eisenstein
  have hi' : Irreducible (f.map coeffMap) := by
    change Irreducible (f.map (baseMap.equivFieldRange.toRingHom.comp (algebraMap P T)))
    rw [← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (f :=
      (Polynomial.mapEquiv baseMap.equivFieldRange.toRingEquiv).toMulEquiv)).mpr hi
  have hr : Polynomial.aeval t (f.map coeffMap) = 0 := by
    simp only [f, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, coeffMap_apply, x, add_neg_cancel]
  rw [← minpoly.eq_of_irreducible_of_monic hi' hr (hf.map _), hf.natDegree_map]
  rw [show f = Polynomial.X ^ 3 - Polynomial.C (-Polynomial.X) by simp [f],
    Polynomial.natDegree_X_pow_sub_C]

private def evaluate : Poly →ₐ[qbar] T := MvPolynomial.aeval ![x, y]

private theorem evaluate_eq (p : Poly) :
    evaluate p = Polynomial.aeval y ((inY p).map coeffMap) := by
  have h : evaluate = (Polynomial.aevalTower (Polynomial.aeval x) y).comp inY.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [evaluate, inY_X₀, Polynomial.aevalTower_C]
    · simp [evaluate, inY_X₁, Polynomial.aevalTower]
  rw [h]
  change (inY p).eval₂ (Polynomial.aeval x).toRingHom y =
    Polynomial.aeval y ((inY p).map coeffMap)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun z => (coeffMap_apply z).symm

private theorem evaluate_equation : evaluate equation = 0 := by
  simpa [evaluate, equation, x, y, map_ofNat] using parametrization t

private theorem minpoly_y : (inY equation).map coeffMap = minpoly E y := by
  have hp : (inY equation).IsMonicOfDegree 3 := inY_eq ▸ cubic_monic_degree Polynomial.X
  have hy0 : Polynomial.aeval y ((inY equation).map coeffMap) = 0 :=
    (evaluate_eq equation).symm.trans evaluate_equation
  have hyi : IsIntegral E y := ⟨_, hp.2.map _, hy0⟩
  have hti : IsIntegral E t := by
    apply (minpoly.ne_zero_iff.mp _)
    intro h
    have hd := t_minpoly
    rw [h, Polynomial.natDegree_zero] at hd
    contradiction
  let Lt := IntermediateField.adjoin E {t}
  let Ly := IntermediateField.adjoin E {y}
  have heq : Lt = Ly := by
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      exact t_mem_of_xy Ly.toSubfield
        (show x ∈ Ly from Ly.algebraMap_mem ⟨x, x_mem_base⟩)
        (IntermediateField.subset_adjoin E _ (Set.mem_singleton _))
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      exact Lt.neg_mem (Lt.pow_mem (Lt.sub_mem Lt.one_mem
        (IntermediateField.subset_adjoin E _ (Set.mem_singleton _))) 3)
  have hdeg : (minpoly E y).natDegree = 3 := by
    calc
      _ = Module.finrank E Ly := (IntermediateField.adjoin.finrank hyi).symm
      _ = Module.finrank E Lt := by rw [heq]
      _ = (minpoly E t).natDegree := IntermediateField.adjoin.finrank hti
      _ = _ := t_minpoly
  apply minpoly.unique_of_degree_le_degree_minpoly E y (hp.2.map _) hy0
  rw [Polynomial.degree_eq_natDegree (hp.2.map coeffMap).ne_zero,
    hp.2.natDegree_map, hp.1, Polynomial.degree_eq_natDegree (minpoly.ne_zero hyi), hdeg]

private theorem kernel_eq : RingHom.ker evaluate.toRingHom = Ideal.span {equation} := by
  have hm : (inY equation).Monic := by rw [inY_eq]; exact (cubic_monic_degree _).2
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change evaluate p = 0 ↔ equation ∣ p
  have hdiv : inY equation ∣ inY p ↔ equation ∣ p := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨inY.symm a, by apply inY.injective; simpa using ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨inY a, map_mul inY _ _⟩
  rw [evaluate_eq, ← hdiv, ← Polynomial.map_dvd_map coeffMap coeffMap_injective hm, minpoly_y]
  exact ⟨minpoly.dvd E y, fun h => by
    obtain ⟨a, ha⟩ := h
    rw [ha, map_mul, minpoly.aeval, zero_mul]⟩

private theorem equation_normalized : lex.leadingCoeff equation = 1 ∧ equation.totalDegree = 3 := by
  let A : Poly := 1 + X 0 + X 1
  let B : Poly := 27 * X 0 * X 1
  let a : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let b : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have h0 : 0 ≺[lex] a := by
    rw [map_zero, lex.toSyn_lt_iff_ne_zero]
    refine lex.toSyn.injective.ne ?_
    change a ≠ 0
    intro h
    simpa [a] using congrArg (fun z : Fin 2 →₀ ℕ => z 0) h
  have hba : b ≺[lex] a := lex_lt_iff.mpr (Finsupp.Lex.single_lt_iff.mpr (by decide))
  have hA : lex.degree A = a := by
    rw [show A = (X 0 : Poly) + (1 + X 1) by unfold A; ac_rfl]
    have hd : lex.degree ((1 : Poly) + X 1) ≺[lex] a := by
      apply lt_of_le_of_lt lex.degree_add_le
      simpa only [sup_lt_iff, lex.degree_one, lex.degree_X] using And.intro h0 hba
    rw [lex.degree_add_of_lt (by simpa only [lex.degree_X] using hd), lex.degree_X]
  have hmA : lex.Monic A := by
    rw [show A = (X 0 : Poly) + (1 + X 1) by unfold A; ac_rfl]
    apply MonomialOrder.Monic.add_of_lt
    · change lex.leadingCoeff (MvPolynomial.monomial a (1 : qbar)) = 1
      exact lex.leadingCoeff_monomial 1
    · refine lt_of_le_of_lt lex.degree_add_le ?_
      simpa only [sup_lt_iff, lex.degree_one, lex.degree_X] using And.intro h0 hba
  have hC : (27 : Poly) = MvPolynomial.C (27 : qbar) := (map_ofNat MvPolynomial.C 27).symm
  have hB : lex.degree B ≼[lex] a + b := by
    calc
      lex.toSyn (lex.degree B) ≤ lex.toSyn (lex.degree ((27 : Poly) * X 0)) +
          lex.toSyn b := by
        have h := lex.toSyn_degree_mul_le (f := (27 : Poly) * X 0) (g := X 1)
        rw [lex.degree_X] at h
        exact h
      _ ≤ lex.toSyn a + lex.toSyn b := by
        apply add_le_add_left
        simpa only [a, hC, lex.degree_C, lex.degree_X, map_zero, zero_add] using
          (lex.toSyn_degree_mul_le (f := (27 : Poly)) (g := X 0))
      _ = _ := (map_add lex.toSyn a b).symm
  have hlt : lex.degree B ≺[lex] lex.degree (A ^ 3) := by
    rw [lex.degree_pow, hA]
    apply lt_of_le_of_lt hB
    rw [map_add, map_nsmul]
    calc
      lex.toSyn a + lex.toSyn b < lex.toSyn a + lex.toSyn a := add_lt_add_right hba _
      _ < 3 • lex.toSyn a := by
        rw [show 3 = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul]
        exact lt_add_of_pos_right _ (by simpa only [map_zero] using h0)
  have hm : lex.Monic equation := by
    change lex.leadingCoeff (A ^ 3 - B) = 1
    rw [lex.leadingCoeff_sub_of_lt hlt]
    exact (hmA.pow (n := 3))
  refine ⟨hm, le_antisymm ?_ ?_⟩
  · have hA' : A.totalDegree ≤ 1 := by
      unfold A
      apply (MvPolynomial.totalDegree_add _ _).trans
      simp only [MvPolynomial.totalDegree_X, max_le_iff, le_refl, and_true]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    have hB' : B.totalDegree ≤ 2 := by
      unfold B
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_X]
      apply Nat.add_le_add_right
      apply (MvPolynomial.totalDegree_mul _ _).trans
      simp [hC]
    change (A ^ 3 - B).totalDegree ≤ 3
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_pow A 3).trans (by omega)) (hB'.trans (by decide)))
  · have hd : lex.degree equation = Finsupp.single 0 3 := by
      change lex.degree (A ^ 3 - B) = _
      rw [lex.degree_sub_of_lt hlt, lex.degree_pow, hA]
      ext i
      fin_cases i <;> simp [a]
    have hs : lex.degree equation ∈ equation.support :=
      MvPolynomial.mem_support_iff.mpr (hm.coeff_degree.trans_ne one_ne_zero)
    rw [hd] at hs
    simpa using MvPolynomial.le_totalDegree hs

private theorem equation_meets : (locus equation).Nonempty := by
  let u : qbar := 1 / 2
  refine ⟨![-u ^ 3, -(1 - u) ^ 3], ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [coords, u]
  · simpa [equation, map_ofNat] using parametrization u

private theorem equation_ne_zero : equation ≠ 0 := by
  intro h
  have hd := equation_normalized.2
  rw [h, MvPolynomial.totalDegree_zero] at hd
  contradiction

private def cubicCurve : Curve where
  poly := equation
  valid := {
    irr := ((Ideal.span_singleton_prime equation_ne_zero).mp
      (kernel_eq ▸ RingHom.ker_isPrime evaluate.toRingHom)).irreducible
    monic := equation_normalized.1
    meets := equation_meets }

private def coordMap : cubicCurve.CoordRing →ₐ[qbar] T :=
  Ideal.Quotient.liftₐ cubicCurve.ideal evaluate fun a ha => by
    change a ∈ Ideal.span {equation} at ha
    rwa [← kernel_eq] at ha

private theorem coordMap_injective : Function.Injective coordMap := by
  apply (injective_iff_map_eq_zero _).2
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  intro hp
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change p ∈ Ideal.span {equation}
  rwa [← kernel_eq]

private def fnMap : cubicCurve.Fn →ₐ[qbar] T := by
  refine IsFractionRing.liftAlgHom (R := qbar) (A := cubicCurve.CoordRing) (K := cubicCurve.Fn)
    (L := T) (g := coordMap) ?_
  exact coordMap_injective

private theorem fnMap_χ (i : Fin 2) : fnMap (cubicCurve.χ i) = ![x, y] i := by
  rw [Curve.χ, fnMap, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

private theorem fnMap_surjective : Function.Surjective fnMap := by
  let L := fnMap.fieldRange
  have ht : t ∈ L := t_mem_of_xy L.toSubfield
    ⟨cubicCurve.χ 0, fnMap_χ 0⟩ ⟨cubicCurve.χ 1, fnMap_χ 1⟩
  have hpoly (p : P) : algebraMap P T p ∈ L := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using L.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact L.mul_mem (L.algebraMap_mem c) (L.pow_mem ht n)
  intro f
  rw [← RatFunc.num_div_denom f]
  exact L.div_mem (hpoly _) (hpoly _)

/-- A normalized cubic with a birational parametrization on the first-coordinate chart. -/
theorem cubic_function_field :
    ∃ s : Curve, s.poly = (1 + X 0 + X 1) ^ 3 - 27 * X 0 * X 1 ∧ s.m = 3 ∧
      ∃ e : s.Fn ≃ₐ[qbar] RatFunc qbar,
        let t := algebraMap (Polynomial qbar) (RatFunc qbar) Polynomial.X
        e (s.χ 0) = -t ^ 3 ∧ e (s.χ 1) = -(1 - t) ^ 3 := by
  refine ⟨cubicCurve, rfl, equation_normalized.2, ?_⟩
  let e := AlgEquiv.ofBijective fnMap ⟨fnMap.injective, fnMap_surjective⟩
  exact ⟨e, fnMap_χ 0, fnMap_χ 1⟩

end

end AbcDConjecture.Plane
