/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! # Integral differential coordinates in a logarithmic chart -/

public section

namespace AbcDConjecture.LogDet

open Vojta.Geometry (dlog dlog_mul dlog_one self_smul_dlog)

variable {k R F : Type*} [Field k] [CommRing R] [Field F]
  [Algebra k R] [Algebra k F] [Algebra R F] [IsScalarTower k R F] {d : ℕ}

local notation "m" => algebraMap R F

/-- The differential of a regular function has regular coordinates in the logarithmic basis.
The coefficient of the ordinary differential of `z i` is multiplied by `z i`. -/
theorem chart_integral_d {z : Fin d → R} (bR : Module.Basis (Fin d) R (KaehlerDifferential k R))
    (hbR : ∀ i, bR i = KaehlerDifferential.D k R (z i))
    (q : Module.Basis (Fin d) F (KaehlerDifferential k F))
    (hq : ∀ i, q i = (m (z i))⁻¹ • KaehlerDifferential.D k F (m (z i)))
    (y : R) (j : Fin d) : q.coord j (KaehlerDifferential.D k F (m y)) ∈ Set.range m := by
  let f := KaehlerDifferential.map k k R F
  let c : Fin d → R := fun i ↦ bR.repr (KaehlerDifferential.D k R y) i * z i
  have h : KaehlerDifferential.D k F (m y) = ∑ i, m (c i) • q i := calc
    _ = f (KaehlerDifferential.D k R y) := (KaehlerDifferential.map_D k k R F y).symm
    _ = _ := by
      rw [← bR.sum_repr (KaehlerDifferential.D k R y), map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change f (_ • bR i) = m (_ * z i) • q i
      rw [map_smul, hbR, KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_smul F,
        map_mul, mul_smul, hq]
      exact congrArg (_ • ·) (self_smul_dlog k (m (z i))).symm
  refine ⟨c j, ?_⟩
  rw [h, Module.Basis.coord_apply]
  exact (congrFun (q.repr_sum_self fun i ↦ m (c i)) j).symm

omit [Algebra k R] [IsScalarTower k R F] in
/-- The logarithmic differential of a chart monomial has the exponents as coordinates. -/
private theorem chart_monomial_dlog {z : Fin d → R} (hz : ∀ i, m (z i) ≠ 0)
    (q : Module.Basis (Fin d) F (KaehlerDifferential k F))
    (hq : ∀ i, q i = dlog k (m (z i))) (e : Fin d → ℕ) :
    dlog k (m (∏ i, z i ^ e i)) = ∑ i, (e i : F) • q i := by
  have hp (i : Fin d) (n : ℕ) : dlog k (m (z i) ^ n) = (n : F) • q i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, dlog_mul k (pow_ne_zero _ (hz i)) (hz i), ih, ← hq,
        Nat.cast_succ, add_smul, one_smul]
  suffices h : ∀ s : Finset (Fin d),
      dlog k (∏ i ∈ s, m (z i) ^ e i) = ∑ i ∈ s, (e i : F) • q i by
    simpa only [map_prod, map_pow] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hnot ih =>
    have hne : (∏ j ∈ s, m (z j) ^ e j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hz j)
    rw [Finset.prod_insert hnot, Finset.sum_insert hnot,
      dlog_mul k (pow_ne_zero _ (hz i)) hne, hp, ih]

/-- The logarithmic differential of a function associated to a chart monomial has regular
coordinates in the logarithmic basis. The unit contributes its ordinary differential times
its inverse, and the monomial contributes its exponents. -/
theorem chart_integral_dlog {z : Fin d → R} (hm : Function.Injective m) (hz : ∀ i, z i ≠ 0)
    (bR : Module.Basis (Fin d) R (KaehlerDifferential k R))
    (hbR : ∀ i, bR i = KaehlerDifferential.D k R (z i))
    (q : Module.Basis (Fin d) F (KaehlerDifferential k F))
    (hq : ∀ i, q i = (m (z i))⁻¹ • KaehlerDifferential.D k F (m (z i)))
    {y : R} (hy : y ≠ 0) (hmon : ∃ e : Fin d → ℕ, Associated y (∏ i, z i ^ e i))
    (j : Fin d) : q.coord j ((m y)⁻¹ • KaehlerDifferential.D k F (m y)) ∈ Set.range m := by
  obtain ⟨e, he⟩ := hmon
  obtain ⟨u, hu⟩ := he.symm
  have hfactor : m (∏ i, z i ^ e i) * m (u : R) = m y := by rw [← map_mul, hu]
  have hprod : m (∏ i, z i ^ e i) ≠ 0 := by
    intro hzero
    apply (map_ne_zero_iff m hm).mpr hy
    rw [← hfactor, hzero, zero_mul]
  have hunit : m (u : R) ≠ 0 := (u.isUnit.map m).ne_zero
  have hinv : m ((u⁻¹ : Rˣ) : R) = (m (u : R))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, Units.inv_mul, map_one]
  have hmono := chart_monomial_dlog (fun i ↦ (map_ne_zero_iff m hm).mpr (hz i)) q hq e
  have hcoord : q.coord j (∑ i, (e i : F) • q i) = (e j : F) := by
    rw [Module.Basis.coord_apply]
    exact congrFun (q.repr_sum_self fun i ↦ (e i : F)) j
  obtain ⟨a, ha⟩ := chart_integral_d bR hbR q hq (u : R) j
  refine ⟨(e j : R) + ((u⁻¹ : Rˣ) : R) * a, ?_⟩
  change m _ = q.coord j (dlog k (m y))
  rw [← hfactor, dlog_mul k hprod hunit, hmono, map_add (q.coord j), hcoord, dlog, map_smul,
    smul_eq_mul, map_add, map_mul, map_natCast, hinv, ha]

end AbcDConjecture.LogDet
