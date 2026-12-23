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
import Mathlib.Logic.Function.Iterate

/-! # A uniform order-loss bound for ordinary iterated derivatives -/

public section

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

/-- Differentiating a regular function once lowers its order by at most one, unless it
vanishes under the derivation. -/
private theorem ord_derivation_bound {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) (D : Derivation k F F) (hD : ∀ f, P.Reg f → P.Reg (D f))
    {g : F} (hg : g ≠ 0) (hreg : P.Reg g) (hdg : D g ≠ 0) :
    P.ord g - 1 ≤ P.ord (D g) := by
  have hdreg : 0 ≤ P.ord (D g) := hD g hreg
  by_cases hpos : 0 < P.ord g
  · obtain ⟨u, hu⟩ := P.exists_ord_one
    have hu0 : u ≠ 0 := by
      intro he
      rw [he, P.ord_zero] at hu
      omega
    have hureg : P.Reg u := by simp [Place.Reg, hu]
    have hpow (m : ℕ) : P.ord (u ^ m) = (m : ℤ) := by
      induction m with
      | zero => simpa using P.ord_algebraMap (1 : k)
      | succ m ih => rw [pow_succ, P.ord_mul (pow_ne_zero _ hu0) hu0, ih, hu, Nat.cast_succ]
    let n := (P.ord g - 1).toNat
    have hn : (n : ℤ) = P.ord g - 1 := Int.toNat_of_nonneg (by omega)
    let q := g / u ^ n.succ
    have hfac : u ^ n.succ * q = g := by
      rw [mul_comm]
      exact div_mul_cancel₀ g (pow_ne_zero _ hu0)
    have hq0 : q ≠ 0 := div_ne_zero hg (pow_ne_zero _ hu0)
    have hq : P.Reg q := by
      have he := P.ord_mul (pow_ne_zero n.succ hu0) hq0
      rw [hfac, hpow, Nat.cast_succ, hn] at he
      change 0 ≤ P.ord q
      omega
    have reg_mul {x y : F} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x * y) := by
      by_cases he : x * y = 0
      · simp [Place.Reg, he, P.ord_zero]
      · obtain ⟨hx0, hy0⟩ := mul_ne_zero_iff.mp he
        simpa only [Place.Reg, P.ord_mul hx0 hy0] using add_nonneg hx hy
    have reg_add {x y : F} (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x + y) := by
      by_cases he : x + y = 0
      · simp [Place.Reg, he, P.ord_zero]
      · exact (le_min hx hy).trans (P.min_ord_le he)
    have reg_nsmul {x : F} (hx : P.Reg x) (m : ℕ) : P.Reg (m • x) := by
      induction m with
      | zero => simp [Place.Reg, P.ord_zero]
      | succ m ih =>
        rw [succ_nsmul]
        exact reg_add ih hx
    let r := u * D q + n.succ • (D u * q)
    have hr : P.Reg r := reg_add (reg_mul hureg (hD q hq))
      (reg_nsmul (reg_mul (hD u hureg) hq) n.succ)
    have hderiv : D g = u ^ n * r := by
      rw [← hfac, D.leibniz, D.leibniz_pow, Nat.succ_sub_one]
      simp only [r, smul_eq_mul, nsmul_eq_mul, pow_succ, mul_add]
      ac_rfl
    have hr0 : r ≠ 0 := by
      intro he
      exact hdg (by rw [hderiv, he, mul_zero])
    rw [hderiv, P.ord_mul (pow_ne_zero _ hu0) hr0, hpow, hn]
    exact le_add_of_nonneg_right hr
  · omega

/-- If a derivation is regular at the place, an iterate of order at most `N` loses at most
`N` zeros from a regular function, and cannot introduce a pole. -/
theorem local_loss {k F : Type*} [Field k] [Field F]
    [Algebra k F] (P : Place k F) (D : Derivation k F F) (hD : ∀ f, P.Reg f → P.Reg (D f))
    {f : F} (hf : f ≠ 0) (hreg : P.Reg f) {l N : ℕ} (hl : l ≤ N) :
    D^[l] f = 0 ∨ max 0 (P.ord f - (N : ℤ)) ≤ P.ord (D^[l] f) := by
  have hiter (j : ℕ) : D^[j] f = 0 ∨
      (D^[j] f ≠ 0 ∧ max 0 (P.ord f - (j : ℤ)) ≤ P.ord (D^[j] f)) := by
    induction j with
    | zero => exact Or.inr ⟨hf, by simpa using max_le hreg (le_refl (P.ord f))⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hzero | ⟨hg, hbound⟩
      · left
        simp [hzero]
      · by_cases hd : D (D^[j] f) = 0
        · exact Or.inl hd
        · have hgreg : P.Reg (D^[j] f) := (le_max_left _ _).trans hbound
          have hstep := ord_derivation_bound P D hD hg hgreg hd
          have hprev := (le_max_right _ _).trans hbound
          refine Or.inr ⟨hd, max_le (hD _ hgreg) ?_⟩
          rw [Nat.cast_succ]
          omega
  refine (hiter l).imp_right fun ⟨_, hb⟩ ↦ le_trans (max_le_max_left 0 ?_) hb
  exact sub_le_sub_left (Int.ofNat_le.mpr hl) _

end AbcDConjecture.LogDet
