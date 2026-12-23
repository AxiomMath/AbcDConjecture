/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Derivation.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local derivatives and jets

A derivation preserving regular functions and lowering order on some function is a
nonvanishing vector field at the place. In characteristic zero, vanishing of the first
`m` jet evaluations of a regular function forces order at least `m`.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four.LowGenus

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

local notation "C" => algebraMap k F

/-- A derivation regular and nonvanishing at a place. Nonvanishing is expressed by
strictly lowering the order of some function with nonzero derivative. -/
public structure Live (δ : Derivation k F F) (P : Place k F) : Prop where
  /-- The derivation preserves regular functions. -/
  reg {z} : P.Reg z → P.Reg (δ z)
  /-- The derivation strictly lowers order on some function with nonzero derivative. -/
  drop : ∃ z, δ z ≠ 0 ∧ P.ord (δ z) < P.ord z

namespace Live

variable {δ : Derivation k F F} {P : Place k F} {z t : F}

/-- All iterates of a regular derivation preserve regularity at the place. -/
public theorem reg_iteratedDerivation (h : Live δ P) (hz : P.Reg z) (i : ℕ) :
    P.Reg ((δ.toLinearMap ^ i) z) := by
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    rw [Module.End.iterate_succ', LinearMap.comp_apply, Derivation.coeFn_coe]
    exact h.reg ih

private theorem log_id (δ : Derivation k F F) {w : F}
    (ht : t ≠ 0) (hw : w ≠ 0) (n : ℤ) :
    t * δ (t ^ n * w) / (t ^ n * w) = C n * δ t + (δ w * w⁻¹) * t := by
  rw [δ.leibniz, δ.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, zpow_sub₀ ht, zpow_one, map_intCast]
  have := zpow_ne_zero n ht
  field_simp
  ring

variable [PlaceTheory.{u, v} k] [IsCurve k F]

/-- A derivation preserving regularity is nonvanishing if some regular function has
nonzero derivative residue. -/
public theorem of_unit (reg : ∀ {z}, P.Reg z → P.Reg (δ z))
    (hz : P.Reg z) (unit : P.res (δ z) ≠ 0) : Live δ P := by
  obtain ⟨ne, ord⟩ := P.res_ne_zero_iff.mp unit
  refine ⟨reg, z - C (P.res z), ?_⟩
  rw [map_sub, δ.map_algebraMap, sub_zero, ord]
  refine ⟨ne, ?_⟩
  rcases P.van_sub_res hz with eq | pos
  · have e := congrArg δ eq
    rw [map_sub, δ.map_algebraMap, sub_zero, map_zero] at e
    exact (ne e).elim
  · exact pos

/-- Multiplying the logarithmic derivative by an order-one parameter makes it regular.
Its residue is the order of the function times the residue of the derivative of the parameter. -/
public theorem log_res (h : Live δ P) (ht : P.ord t = 1) (hz : z ≠ 0) :
    P.Reg (t * δ z / z) ∧ P.res (t * δ z / z) = (P.ord z : k) * P.res (δ t) := by
  have vt : P.Van t := .inr (by omega)
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  generalize hn : P.ord z = n
  let w := z / t ^ n
  have tn := zpow_ne_zero n t0
  have w0 := div_ne_zero hz tn
  have ow : P.ord w = 0 := by
    rw [show w = _ / _ from rfl, P.ord_div hz tn, P.ord_zpow, hn, ht, mul_one, sub_self]
  have vw := P.van_mul (P.reg_mul (h.reg ow.ge) (P.reg_inv_iff.mpr ow.le)) vt
  have rt := h.reg (P.reg_of_van vt)
  have rc := P.reg_algebraMap n
  rw [show z = t ^ n * w by exact (mul_div_cancel₀ z tn).symm, log_id δ t0 w0]
  refine ⟨P.reg_add (P.reg_mul rc rt) (P.reg_of_van vw), ?_⟩
  rw [P.res_add (P.reg_mul rc rt) (P.reg_of_van vw),
    (P.res_eq_zero_iff (P.reg_of_van vw)).mpr vw, add_zero,
    P.res_mul rc rt, P.res_algebraMap]

/-- The derivative of any order-one parameter has nonzero residue. -/
public theorem speed (h : Live δ P) (ht : P.ord t = 1) : P.res (δ t) ≠ 0 := by
  have t0 := P.ne_zero_of_ord_ne (by omega : P.ord t ≠ 0)
  obtain ⟨z, ne, lt⟩ := h.drop
  have z0 : z ≠ 0 := by rintro rfl; simp at ne
  obtain ⟨reg, eq⟩ := h.log_res ht z0
  intro zero
  rw [zero, mul_zero, P.res_eq_zero_iff reg, P.van_iff (div_ne_zero (mul_ne_zero t0 ne) z0),
    P.ord_div (mul_ne_zero t0 ne) z0, P.ord_mul t0 ne] at eq
  omega

variable [CharZero k]

/-- In characteristic zero, a nonvanishing derivation lowers every nonzero order by exactly one. -/
public theorem order (h : Live δ P) (hz : P.ord z ≠ 0) :
    δ z ≠ 0 ∧ P.ord (δ z) = P.ord z - 1 := by
  have z0 := P.ne_zero_of_ord_ne hz
  obtain ⟨t, t0, ht⟩ := P.exists_ord_eq 1
  have ne : P.res (t * δ z / z) ≠ 0 := by
    rw [(h.log_res ht z0).2]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hz) (h.speed ht)
  have d : δ z ≠ 0 := by intro e; simp [e] at ne
  have eq := (P.res_ne_zero_iff.mp ne).2
  rw [P.ord_div (mul_ne_zero t0 d) z0, P.ord_mul t0 d] at eq
  exact ⟨d, by omega⟩

/-- If the residues of the first `m` iterates (starting at zero) of a nonzero regular
function vanish, then its order is at least `m`. -/
public theorem vanishing (h : Live δ P) (hz : P.Reg z) (ne : z ≠ 0)
    {m : ℕ} (jet : ∀ i < m, P.res ((δ.toLinearMap ^ i) z) = 0) : m ≤ P.ord z := by
  induction m generalizing z with
  | zero => exact hz
  | succ m ih =>
    have pos : P.res z = 0 := by simpa using jet 0 (Nat.zero_lt_succ m)
    rw [P.res_eq_zero_iff hz, P.van_iff ne] at pos
    obtain ⟨d, eq⟩ := h.order pos.ne'
    have := ih (h.reg hz) d (fun i hi => by
      simpa only [Module.End.iterate_succ, LinearMap.comp_apply, Derivation.coeFn_coe]
        using jet (i + 1) (Nat.succ_lt_succ hi))
    omega

end Live
end AbcDConjecture.Vojta.Unbounded.Four.LowGenus
