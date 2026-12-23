/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.AffineChart
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Sum of orders at zeros

Use the fundamental identity for Dedekind domains (ramification and
inertia). Via inversion this gives finiteness for principal divisors
and degree of poles.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

namespace FunctionField

universe u v

variable {k : Type u} [Field k]

open Polynomial IsDedekindDomain Module
open scoped RingTheory IntermediateField

private theorem inertia_one [IsAlgClosed k] {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [Algebra.FiniteType k S] (p : Ideal R) (m : Ideal S)
    [p.IsMaximal] [m.IsMaximal] [m.LiesOver p] :
    m.inertiaDeg R = 1 := by
  let := Ideal.Quotient.field p
  rw [Ideal.inertiaDeg_eq_of_isMaximal p m, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨(algebraMap (R ⧸ p) (S ⧸ m)).injective, fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := constants_surj (k := k) m y
  exact ⟨algebraMap k _ a, (IsScalarTower.algebraMap_apply k (R ⧸ p) (S ⧸ m) a).symm⟩

variable {F : Type v} [Field F] [Algebra k F]

/-- In the normalized local order, a base parameter has order equal to its ramification index. -/
public theorem ord_eq_e {A : Subalgebra k F} [IsDedekindDomain A] [IsFractionRing A F]
    {R : Type*} [CommRing R] [Algebra R A] (m : HeightOneSpectrum A)
    (r : R) (hr : algebraMap R A r ≠ 0) :
    (atPrime m).ord (algebraMap A F (algebraMap R A r)) =
    (Ideal.span {r}).ramificationIdx' m.asIdeal := by
  have h : (Ideal.span {r}).map (algebraMap R A) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
    exact hr
  rw [ord_at, m.valuation_of_algebraMap, m.intValuation_eq_exp_neg_multiplicity hr,
    WithZero.log_exp, neg_neg,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity h m.isPrime,
    Ideal.map_span, Set.image_singleton]

/-- In an affine Dedekind chart over a one-dimensional domain, the prime at a place lies
above the principal prime `(r)` precisely when the image of `r` vanishes at the place. -/
public theorem liesOver_span_iff_van {A : Subalgebra k F} [IsDedekindDomain A] [IsFractionRing A F]
    {R : Type*} [CommRing R] [IsDomain R] [Ring.KrullDimLE 1 R] [Algebra R A]
    (m : HeightOneSpectrum A) {r : R} (hr : Prime r) :
    m.asIdeal.LiesOver (Ideal.span {r}) ↔ (atPrime m).Van (algebraMap R A r : A) :=
  (Ideal.liesOver_span_iff m.isPrime.ne_top hr).trans (van_in m _).symm

variable [CharZero k] [IsAlgClosed k]

/-- The sum of the orders at the zeros equals the degree of the function. -/
public theorem zeros [IsCurve k F] {x : F} (hx : Nonconstant k x) :
    ∃ s : Finset (Place k F), (∀ P, P ∈ s ↔ 0 < P.ord x) ∧
      ∑ P ∈ s, P.ord x = finrank k⟮x⟯ F := by
  obtain ⟨_, _, _, hr, A, _, _, _, _, ha, _, _, _, hxA⟩ := chart_full hx
  have := FaithfulSMul.of_field_isFractionRing k[X] A (RatFunc k) F
  let p : Ideal k[X] := Ideal.span {X}
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp X_ne_zero
  have : p.IsMaximal :=
    ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X).isMaximal hp
  have lies (m : HeightOneSpectrum A) : m.asIdeal.LiesOver p ↔ 0 < (atPrime m).ord x := by
    rw [← (atPrime m).van_iff hx.ne_zero, ← hxA]
    exact liesOver_span_iff_van m prime_X
  let t := p.primesOver A
  let : Fintype t := (Algebra.QuasiFinite.finite_primesOver (S := A) p).fintype
  have iff_mem (q : Ideal A) : q ∈ t ↔ q.IsPrime ∧ q.LiesOver p := Iff.rfl
  let prime (q : t) : HeightOneSpectrum A :=
    have := ((iff_mem _).mp q.property).2
    ⟨q.val, ((iff_mem _).mp q.property).1, Ideal.ne_bot_of_liesOver_of_ne_bot hp _⟩
  let f : t ↪ Place k F :=
    ⟨fun q ↦ atPrime (prime q), fun _ _ e ↦
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (atPrime_inj e))⟩
  refine ⟨Finset.univ.map f, fun P ↦ ?_, ?_⟩
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨q, -, rfl⟩
      exact (lies (prime q)).mp (((iff_mem _).mp q.property).2)
    · intro hP
      obtain ⟨m, rfl⟩ := ha.surj hP.le
      exact ⟨⟨_, (iff_mem _).mpr ⟨m.isPrime, (lies m).mpr hP⟩⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map, ← hr, IsFractionRing.finrank_eq k[X] (RatFunc k) A F,
      ← Ideal.sum_ramification_inertia_eq_finrank p A, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q _ ↦ ?_)
    let m := prime q
    change (atPrime m).ord x = (↑(m.asIdeal.ramificationIdx k[X] * m.asIdeal.inertiaDeg k[X]) : ℤ)
    have : m.asIdeal.LiesOver p := ((iff_mem _).mp q.property).2
    have := HeightOneSpectrum.isMaximal m
    rw [inertia_one (k := k) p m.asIdeal, mul_one,
      ← Ideal.ramificationIdx'_eq_ramificationIdx p m.asIdeal hp, ← hxA]
    exact ord_eq_e m X (fun e ↦ hx.ne_zero (by rw [← hxA, e]; rfl))

private theorem support : FinitenessOfSupport.{u, v} k where
  toPlaceTheory := placeTheory
  finite {F} _ _ _ x := by
    by_cases hx : Nonconstant k x
    · obtain ⟨s, hs, -⟩ := zeros hx
      obtain ⟨t, ht, -⟩ := zeros hx.inv
      refine (s.finite_toSet.union t.finite_toSet).subset (fun P (h : P.ord x ≠ 0) ↦ ?_)
      change P ∈ s ∨ P ∈ t
      rw [hs, ht, P.ord_inv]
      omega
    obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp

attribute [local instance] support

open IntermediateField

/-- Divisor theory for geometric curve fields in characteristic zero. -/
public theorem divisorTheory : DivisorTheory.{u, v} k where
  toFinitenessOfSupport := support
  fdeg_eq {F} _ _ _ x hx := by
    have le (z : F) : k⟮z⁻¹⟯ ≤ k⟮z⟯ :=
      adjoin_simple_le_iff.mpr (k⟮z⟯.inv_mem (mem_adjoin_simple_self k z))
    have he : k⟮x⁻¹⟯ = k⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    obtain ⟨s, hs, h⟩ := zeros hx.inv
    have heq : (poles (k := k) x).support = s := by
      ext P
      rw [hs, Finsupp.mem_support_iff, Ne, poles_apply_eq_zero, Place.Reg, P.ord_inv]
      omega
    rw [← Int.ofNat_inj, ← deg_poles, deg_apply, heq, ← he, ← h]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [hs, P.ord_inv, neg_pos] at hP
    rw [poles_apply_of_neg hP, P.ord_inv]
  separate := separate

end FunctionField

end AbcDConjecture.Vojta.Unbounded.Four
