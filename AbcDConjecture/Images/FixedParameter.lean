/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import AbcDConjecture.Geometry.Plane.Parameter
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Classification
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.PoleFiltration
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CurveField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.Places
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases

/-! # Remark 6.2: a genus-zero parameter fixed by scalar conjugation -/

namespace AbcDConjecture.Images

open Transcendence (qbar)
open Vojta.Unbounded.Four
open Vojta.Unbounded.Four.LowGenus (Below Leading)
open scoped IntermediateField

attribute [local instance] FunctionField.divisorTheory FunctionField.weakRR

variable {s : Curve}

private def pullbackPlace (σ : qbar ≃ₐ[ℚ] qbar) (e : s.Fn ≃+* s.Fn)
    (he : ∀ b, e (algebraMap qbar s.Fn b) = algebraMap qbar s.Fn (σ b))
    (P : Place qbar s.Fn) : Place qbar s.Fn where
  ord z := P.ord (e z)
  ord_zero := by simp
  ord_mul hx hy := by rw [map_mul, P.ord_mul (by simpa) (by simpa)]
  min_ord_le h := by
    rw [map_add]
    exact P.min_ord_le (by rwa [← map_add, map_ne_zero_iff _ e.injective])
  ord_algebraMap b := by rw [he, P.ord_algebraMap]
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨e.symm z, by simpa⟩

private theorem pullbackPlace_injective (σ : qbar ≃ₐ[ℚ] qbar) (e : s.Fn ≃+* s.Fn)
    (he : ∀ b, e (algebraMap qbar s.Fn b) = algebraMap qbar s.Fn (σ b)) :
    Function.Injective (pullbackPlace σ e he) := by
  intro P Q h
  apply Place.ext
  intro z
  have h' := congrArg (fun R : Place qbar s.Fn ↦ R.ord (e.symm z)) h
  change P.ord (e (e.symm z)) = Q.ord (e (e.symm z)) at h'
  simpa only [e.apply_symm_apply] using h'

private theorem pullback_res (σ : qbar ≃ₐ[ℚ] qbar) (e : s.Fn ≃+* s.Fn)
    (he : ∀ b, e (algebraMap qbar s.Fn b) = algebraMap qbar s.Fn (σ b))
    {P : Place qbar s.Fn} {z : s.Fn} (hz : P.Reg (e z)) :
    (pullbackPlace σ e he P).res z = σ.symm (P.res (e z)) := by
  apply Place.res_eq_of_van_sub
  have h := P.van_sub_res hz
  rw [Place.Van] at h ⊢
  rw [← map_eq_zero_iff e e.injective (x := z - _)]
  change e (z - _) = 0 ∨ 0 < P.ord (e (z - _))
  simpa only [map_sub, he, AlgEquiv.apply_symm_apply] using h

private theorem chart_regular {x : Fin 2 → qbar} (hx : U x) {P : Place qbar s.Fn}
    (hP : P.res ∘ s.χ = x) : ∀ i, P.Reg (s.χ i) := by
  intro i
  apply P.reg_of_res_ne
  change (P.res ∘ s.χ) i ≠ 0
  rw [hP]
  fin_cases i
  · exact hx 1
  · exact hx 2

private theorem chart_lifts {x : Fin 2 → qbar} (hx : x ∈ locus s.poly) :
    ∃ P : Place qbar s.Fn, P.res ∘ s.χ = x := by
  obtain ⟨P, hP⟩ := s.exists_lift hx
  refine ⟨P, funext fun i ↦ ?_⟩
  fin_cases i
  · exact congrFun hP 1
  · exact congrFun hP 2

private theorem quotient_of_chart (w : s.Fn) :
    ∃ A B : Poly, MvPolynomial.aeval s.χ B ≠ 0 ∧
      w = MvPolynomial.aeval s.χ A / MvPolynomial.aeval s.χ B := by
  obtain ⟨a, b, hb, hw⟩ := IsFractionRing.div_surjective s.CoordRing w
  obtain ⟨A, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨A, B, ?_, by simpa only [s.aeval_apply] using hw.symm⟩
  rw [s.aeval_apply]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

private theorem unique_lifts_off_finite (hg : s.g = 0) :
    ∃ T : Set (Fin 2 → qbar), T.Finite ∧
      ∀ x ∈ locus s.poly, x ∉ T → ∃! P : Place qbar s.Fn, P.res ∘ s.χ = x := by
  obtain ⟨O⟩ := nonempty_place (k := qbar) s.Fn
  obtain ⟨w, hw⟩ := LowGenus.exists_line hg O
  have hn := hw.nonconstant (by decide)
  have hgen := (fdeg_eq_one_iff hn).mp hw.degree
  have hi := (Plane.rational_parameter w hn hgen).2.1.injective
  obtain ⟨A, B, hb, hq⟩ := quotient_of_chart w
  let S : Set (Place qbar s.Fn) := {P | P.res (MvPolynomial.aeval s.χ B) = 0}
  have hS : S.Finite := by
    simpa [S] using (Filter.eventually_cofinite.mp (eventually_res_ne_zero hb))
  refine ⟨(fun P : Place qbar s.Fn ↦ P.res ∘ s.χ) '' S, hS.image _, ?_⟩
  intro x hx hT
  have hvalue (P : Place qbar s.Fn) (hP : P.res ∘ s.χ = x) :
      P.value w = some (MvPolynomial.eval x A / MvPolynomial.eval x B) := by
    have hreg := chart_regular hx.1 hP
    have hne : P.res (MvPolynomial.aeval s.χ B) ≠ 0 :=
      fun h ↦ hT ⟨P, h, hP⟩
    have hord := (P.res_ne_zero_iff.mp hne).2
    rw [hq]
    refine P.value_eq_some_iff.mpr ⟨?_, ?_⟩
    · rw [div_eq_mul_inv]
      exact P.reg_mul (P.reg_mv hreg A) (P.reg_inv_iff.mpr hord.le)
    · rw [P.res_div (P.reg_mv hreg A) hord.le, P.res_mv hreg, P.res_mv hreg, hP]
  obtain ⟨P, hP⟩ := chart_lifts hx
  exact ⟨P, hP, fun Q hQ ↦ hi ((hvalue Q hQ).trans (hvalue P hP).symm)⟩

private def FixedLift (P : Place qbar s.Fn) : Prop :=
  ∀ (σ : qbar ≃ₐ[ℚ] qbar) (e : s.Fn ≃+* s.Fn)
    (he : ∀ b, e (algebraMap qbar s.Fn b) = algebraMap qbar s.Fn (σ b)),
    (∀ i, e (s.χ i) = s.χ i) → pullbackPlace σ e he P = P

private theorem fixed_lift {x : Fin 2 → qbar} (hx : U x)
    (hrat : ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar))
    {P : Place qbar s.Fn} (hP : P.res ∘ s.χ = x)
    (hu : ∀ Q : Place qbar s.Fn, Q.res ∘ s.χ = x → Q = P) : FixedLift P := by
  intro σ e he hχ
  apply hu
  funext i
  change (pullbackPlace σ e he P).res (s.χ i) = x i
  have hreg : P.Reg (e (s.χ i)) := by
    rw [hχ]
    exact chart_regular hx hP i
  rw [pullback_res σ e he hreg, hχ]
  change σ.symm ((P.res ∘ s.χ) i) = x i
  rw [hP]
  have hb : ∀ i : Fin 2, x i ∈ (⊥ : IntermediateField ℚ qbar) := by
    intro i
    fin_cases i
    · exact hrat 1
    · exact hrat 2
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp (hb i)
  rw [← hr, AlgEquiv.commutes]

private theorem exists_three_fixed_lifts (hg : s.g = 0)
    (hinf : {x ∈ locus s.poly | ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)}.Infinite) :
    ∃ O P Q : Place qbar s.Fn,
      P ≠ O ∧ Q ≠ O ∧ P ≠ Q ∧ FixedLift O ∧ FixedLift P ∧ FixedLift Q := by
  classical
  obtain ⟨T, hf, hT⟩ := unique_lifts_off_finite hg
  have hi := hinf.sdiff hf
  obtain ⟨a, ha⟩ := hi.nonempty
  obtain ⟨b, hb, hba⟩ := hi.exists_notMem_finset {a}
  obtain ⟨c, hc, hcab⟩ := hi.exists_notMem_finset {a, b}
  obtain ⟨O, hO, hOu⟩ := hT a ha.1.1 ha.2
  obtain ⟨P, hP, hPu⟩ := hT b hb.1.1 hb.2
  obtain ⟨Q, hQ, hQu⟩ := hT c hc.1.1 hc.2
  refine ⟨O, P, Q, ?_, ?_, ?_, fixed_lift ha.1.1.1 ha.1.2 hO hOu,
    fixed_lift hb.1.1.1 hb.1.2 hP hPu, fixed_lift hc.1.1.1 hc.1.2 hQ hQu⟩
  · rintro rfl
    exact hba (by rw [← hP, hO]; simp)
  · rintro rfl
    exact hcab (by rw [← hQ, hO]; simp)
  · rintro rfl
    exact hcab (by rw [← hQ, hP]; simp)

private theorem normalized_parameter (hg : s.g = 0) {O P Q : Place qbar s.Fn}
    (hp : P ≠ O) (hq : Q ≠ O) (hpq : P ≠ Q) :
    ∃ t : s.Fn, Leading O 1 t ∧ P.res t = 0 ∧ Q.res t = 1 := by
  obtain ⟨v, hv⟩ := LowGenus.exists_line hg O
  have hvn := hv.nonconstant (by decide)
  have hvg := (fdeg_eq_one_iff hvn).mp hv.degree
  have hne : Q.res v - P.res v ≠ 0 := by
    intro h
    apply hpq
    apply (Plane.rational_parameter v hvn hvg).2.1.injective
    change P.value v = Q.value v
    rw [P.value_eq_some (hv.reg hp), Q.value_eq_some (hv.reg hq), sub_eq_zero.mp h]
  let d := Q.res v - P.res v
  let t := algebraMap qbar s.Fn d⁻¹ * (v - algebraMap qbar s.Fn (P.res v))
  have hc := (hv.shift (P.res v) (by decide)).cmul (inv_ne_zero hne)
  refine ⟨t, hc, ?_, ?_⟩
  · dsimp [t]
    rw [P.res_mul (P.reg_algebraMap _) (P.reg_sub (hv.reg hp) (P.reg_algebraMap _)),
      P.res_sub (hv.reg hp) (P.reg_algebraMap _), P.res_algebraMap, P.res_algebraMap,
      sub_self, mul_zero]
  · dsimp [t]
    rw [Q.res_mul (Q.reg_algebraMap _) (Q.reg_sub (hv.reg hq) (Q.reg_algebraMap _)),
      Q.res_sub (hv.reg hq) (Q.reg_algebraMap _), Q.res_algebraMap, Q.res_algebraMap]
    exact inv_mul_cancel₀ hne

private theorem leading_unique {O P Q : Place qbar s.Fn} (hp : P ≠ O) (hq : Q ≠ O)
    (hpq : P ≠ Q) {t u : s.Fn} (ht : Leading O 1 t) (hu : Leading O 1 u)
    (hP : P.res u = P.res t) (hQ : Q.res u = Q.res t) : u = t := by
  have hrP : P.res (u - t) = 0 := by rw [P.res_sub (hu.reg hp) (ht.reg hp), hP, sub_self]
  have hrQ : Q.res (u - t) = 0 := by rw [Q.res_sub (hu.reg hq) (ht.reg hq), hQ, sub_self]
  have hbound := hu.toBelow.sub ht.toBelow
  have hn : ¬ Leading O 1 (u - t) := fun h ↦ hpq (h.injective_one hp hq (hrP.trans hrQ.symm))
  have hreg := (hbound.drop hn).reg_all
  obtain ⟨b, hb⟩ := constant_of_reg hreg
  rw [← hb, P.res_algebraMap] at hrP
  exact sub_eq_zero.mp (by rw [← hb, hrP, map_zero])

/-- For §6 Remark 6.2, three uniquely lifted rational chart points pin a generating
parameter on the geometric normalization, even for a singular plane curve. -/
public theorem exists_fixed_parameter (s : Curve) (hg : s.g = 0)
    (hinf : {x ∈ locus s.poly | ∀ i, coords x i ∈ (⊥ : IntermediateField ℚ qbar)}.Infinite) :
    ∃ t : s.Fn, Nonconstant qbar t ∧ qbar⟮t⟯ = ⊤ ∧
      ∀ (σ : qbar ≃ₐ[ℚ] qbar) (e : s.Fn ≃+* s.Fn),
        (∀ b, e (algebraMap qbar s.Fn b) = algebraMap qbar s.Fn (σ b)) →
        (∀ i, e (s.χ i) = s.χ i) → e t = t := by
  obtain ⟨O, P, Q, hp, hq, hpq, hO, hP, hQ⟩ := exists_three_fixed_lifts hg hinf
  obtain ⟨t, ht, hpt, hqt⟩ := normalized_parameter hg hp hq hpq
  have hn := ht.nonconstant (by decide)
  refine ⟨t, hn, (fdeg_eq_one_iff hn).mp ht.degree, ?_⟩
  intro σ e he hχ
  have ho : O.ord (e t) = O.ord t :=
    congrArg (fun R : Place qbar s.Fn ↦ R.ord t) (hO σ e he hχ)
  have ht' : Leading O 1 (e t) := by
    refine Leading.of_pos (ho.trans ht.ord) (fun {R} hR ↦ ?_) (by decide)
    change (pullbackPlace σ e he R).Reg t
    apply ht.reg
    intro h
    exact hR (pullbackPlace_injective σ e he (h.trans (hO σ e he hχ).symm))
  apply leading_unique hp hq hpq ht ht'
  · have hr := pullback_res σ e he (ht'.reg hp)
    rw [hP σ e he hχ, hpt] at hr
    rw [hpt]
    simpa using (congrArg σ hr).symm
  · have hr := pullback_res σ e he (ht'.reg hq)
    rw [hQ σ e he hχ, hqt] at hr
    rw [hqt]
    simpa using (congrArg σ hr).symm

end AbcDConjecture.Images
