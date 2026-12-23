/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.LogDet.FieldCoordinates
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.AffineChart
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import AbcDConjecture.Vojta.Unbounded.Four.LowGenus.Jets
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Kaehler.Basic

/-! # Differentiating functions with respect to a local parameter -/

public section

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four
open scoped IntermediateField

variable {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
  [IsCurve k F]

/-- A nonconstant function determines a normalized field derivation. Every ground-field
linear derivation is its multiple by the derivative of the parameter. -/
theorem exists_parameter_derivation {t : F} (ht : Nonconstant k t) :
    ∃ D : Derivation k F F, D t = 1 ∧ ∀ E : Derivation k F F, E = E t • D := by
  let ts : Fin 1 → F := fun _ ↦ t
  have hi : AlgebraicIndependent k ts :=
    (algebraicIndependent_singleton_iff (0 : Fin 1)).mpr ht.transcendental
  have hfinite : Module.Finite k⟮t⟯ F := ht.finite
  have halg : Algebra.IsAlgebraic k⟮t⟯ F := Algebra.IsAlgebraic.of_finite k⟮t⟯ F
  have hrange : Set.range ts = {t} := Set.range_const
  have htb : IsTranscendenceBasis k ts := hi.isTranscendenceBasis_iff_isAlgebraic.mpr (by
    rw [hrange, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact halg)
  obtain ⟨b, hb, _⟩ := field_coordinates ts htb (fun _ ↦ ht.ne_zero)
  let d := KaehlerDifferential.D k F
  let D := (t⁻¹ • b.coord 0).compDer d
  have hb₀ : b 0 = t⁻¹ • d t := hb 0
  have hd : d t = t • b 0 := by rw [hb₀, smul_inv_smul₀ ht.ne_zero]
  have hD : D t = 1 := by
    change (t⁻¹ • b.coord 0) (d t) = 1
    rw [LinearMap.smul_apply, hd, map_smul, Module.Basis.coord_apply]
    simp [ht.ne_zero]
  refine ⟨D, hD, fun E ↦ ?_⟩
  let E' := E t • D
  have he : E' t = E t := by simp [E', Derivation.smul_apply, hD]
  have he' : E.liftKaehlerDifferential = E'.liftKaehlerDifferential := by
    apply b.ext
    intro i
    have hi' : i = 0 := Subsingleton.elim _ _
    subst i
    rw [hb₀, map_smul, map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, he]
  have hc := congrArg (fun L : KaehlerDifferential k F →ₗ[F] F ↦ L.compDer d) he'
  change E.liftKaehlerDifferential.compDer (KaehlerDifferential.D k F) =
    E'.liftKaehlerDifferential.compDer (KaehlerDifferential.D k F) at hc
  simpa only [Derivation.liftKaehlerDifferential_comp] using hc

/-- Relative to any normalized parameter derivation, a derivation's scalar is its value on
that parameter. -/
theorem derivation_eq_smul_of_normalized {t : F} (ht : Nonconstant k t)
    {D : Derivation k F F} (hD : D t = 1) (E : Derivation k F F) : E = E t • D := by
  obtain ⟨D₀, _, hn⟩ := exists_parameter_derivation ht
  have he : D = D₀ := by simpa only [hD, one_smul] using hn D
  simpa only [he] using hn E

omit [CharZero k] [IsAlgClosed k] [IsCurve k F] in
/-- After multiplying by one fixed power of the uniformizer, a derivation is regular on
all of the affine chart. -/
private theorem exists_regular_on_chart (P : Place k F) {u : F} (hu : P.ord u = 1)
    (D : Derivation k F F) (A : Subalgebra k F) [Algebra.FiniteType k A] (hA : A ≤ P.O) :
    ∃ n : ℕ, ∀ x : A, P.Reg ((u ^ n • D) x) := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  let n := s.sup fun x ↦ (-P.ord (D x)).toNat
  let δ := u ^ n • D
  let B : Subalgebra k A :=
    { carrier := {x | P.Reg (δ x)}
      zero_mem' := by change P.Reg (δ 0); rw [map_zero]; exact P.reg_zero
      one_mem' := by change P.Reg (δ 1); rw [Derivation.map_one_eq_zero]; exact P.reg_zero
      add_mem' := by
        intro x y hx hy
        change P.Reg (δ ((x : F) + (y : F)))
        rw [map_add]
        exact P.reg_add hx hy
      mul_mem' := by
        intro x y hx hy
        change P.Reg (δ ((x : F) * (y : F)))
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
        exact P.reg_add (P.reg_mul (hA x.property) hy) (P.reg_mul (hA y.property) hx)
      algebraMap_mem' := by
        intro a
        change P.Reg (δ (algebraMap k F a))
        rw [δ.map_algebraMap]
        exact P.reg_zero }
  have hB : Algebra.adjoin k (s : Set A) ≤ B := by
    apply Algebra.adjoin_le
    intro x hx
    change P.Reg (u ^ n * D x)
    by_cases hd : D x = 0
    · simp [hd]
    · have hu₀ : u ≠ 0 := P.ne_zero_of_ord_ne (hu.trans_ne (by decide))
      have hn : (-P.ord (D x)).toNat ≤ n :=
        Finset.le_sup (s := s) (f := fun y : A ↦ (-P.ord (D y)).toNat) (show x ∈ s from hx)
      rw [Place.Reg, P.ord_mul (pow_ne_zero _ hu₀) hd, P.ord_pow, hu, mul_one]
      omega
  rw [hs] at hB
  exact ⟨n, fun x ↦ hB (show x ∈ (⊤ : Subalgebra k A) from trivial)⟩

/-- The same bound holds on the localization: differentiating `x * d = z` allows one to
solve for the derivative of `x` when `d` is a local unit. -/
private theorem exists_regular_on_local_ring (P : Place k F) {u : F} (hu : P.ord u = 1)
    (D : Derivation k F F) : ∃ n : ℕ, ∀ x, P.Reg x → P.Reg ((u ^ n • D) x) := by
  have hu' : u ∈ P.O := by rw [P.mem_O, Place.Reg, hu]; decide
  have hnc : Nonconstant k u := P.nonconstant_of_ord_ne (hu.trans_ne (by decide))
  obtain ⟨A, _, _, _, hA⟩ := FunctionField.chart hnc
  obtain ⟨n, hn⟩ := exists_regular_on_chart P hu D A (hA.le_O hu')
  obtain ⟨m, rfl⟩ := hA.surj hu'
  let δ := u ^ n • D
  refine ⟨n, fun x hx ↦ ?_⟩
  obtain ⟨z, d, hd⟩ := m.exists_primeCompl_mul_eq_of_integer x ((FunctionField.reg_at m).mp hx)
  change x * (d.val : F) = (z : F) at hd
  have hv : ¬ (FunctionField.atPrime m).Van (d.val : F) :=
    fun h ↦ d.property ((FunctionField.van_in m d.val).mp h)
  have hd₀ : (d.val : F) ≠ 0 := fun e ↦ hv (.inl e)
  have hdInv : (FunctionField.atPrime m).Reg (d.val : F)⁻¹ :=
    (Place.reg_inv_iff _).mpr (le_of_not_gt fun h ↦ hv (.inr h))
  have he := congrArg δ hd
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_comm, ← eq_sub_iff_add_eq] at he
  have he' : δ x = (d.val : F)⁻¹ * (δ z - x * δ d.val) := by
    rw [← he, ← mul_assoc, inv_mul_cancel₀ hd₀, one_mul]
  change (FunctionField.atPrime m).Reg (δ x)
  rw [he']
  exact Place.reg_mul _ hdInv (Place.reg_sub _ (hn z) (Place.reg_mul _ hx (hn d.val)))

/-- Each step of the residue approximation removes one power from the regularity bound. -/
private theorem regular_of_power_bound (P : Place k F) {u : F} (hu : P.ord u = 1)
    {D : Derivation k F F} (hD : D u = 1) (n : ℕ)
    (hn : ∀ x, P.Reg x → P.Reg (u ^ n * D x)) : ∀ x, P.Reg x → P.Reg (D x) := by
  have := FunctionField.placeTheory (k := k)
  have hu₀ : u ≠ 0 := P.ne_zero_of_ord_ne (hu.trans_ne (by decide))
  have huReg : P.Reg u := by rw [Place.Reg, hu]; decide
  induction n with
  | zero => simpa only [pow_zero, one_mul] using hn
  | succ n ih =>
    apply ih
    intro x hx
    let a := algebraMap k F (P.res x)
    let w := (x - a) / u
    have hw : P.Reg w := by
      rcases P.van_sub_res hx with h | h
      · change x - a = 0 at h
        simp [w, h]
      · exact (P.reg_div_iff (P.ne_zero_of_ord_ne h.ne') hu₀).mpr (by omega)
    have hx' : x = a + u * w := by
      rw [show w = (x - a) / u from rfl, mul_div_cancel₀ _ hu₀, add_sub_cancel]
    have hDx : D x = u * D w + w := by
      conv_lhs => rw [hx']
      rw [map_add, D.map_algebraMap, zero_add, D.leibniz, hD, smul_eq_mul, smul_eq_mul, mul_one]
    rw [hDx, mul_add, ← mul_assoc, ← pow_succ, add_comm]
    exact P.reg_add (P.reg_mul (P.reg_pow huReg n) hw) (hn w hw)

/-- Differentiation in a uniformizer preserves the valuation ring and lowers every nonzero
order by exactly one in characteristic zero. -/
theorem exists_uniformizer_derivation {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] (P : Place k F)
    (u : F) (hu : P.ord u = 1) : ∃ D : Derivation k F F, D u = 1 ∧
      (∀ D' : Derivation k F F, D' u = 1 → D' = D) ∧ (∀ f, P.Reg f → P.Reg (D f)) ∧
      ∀ f, P.ord f ≠ 0 → D f ≠ 0 ∧ P.ord (D f) = P.ord f - 1 := by
  have hnc : Nonconstant k u := P.nonconstant_of_ord_ne (hu.trans_ne (by decide))
  obtain ⟨D, hD, huniq⟩ := exists_parameter_derivation hnc
  obtain ⟨n, hn⟩ := exists_regular_on_local_ring P hu D
  have hreg : ∀ x, P.Reg x → P.Reg (D x) := regular_of_power_bound P hu hD n hn
  have := FunctionField.placeTheory (k := k)
  have hlive : LowGenus.Live D P := .of_unit (fun {_} ↦ hreg _) (by rw [Place.Reg, hu]; decide)
    (by rw [hD, P.res_one]; exact one_ne_zero)
  exact ⟨D, hD, fun E hE ↦ by simpa only [hE, one_smul] using huniq E, hreg,
    fun _ ↦ hlive.order⟩

end AbcDConjecture.LogDet
