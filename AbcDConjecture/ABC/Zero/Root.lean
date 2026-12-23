/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Extracting p-th roots using derivations
-/

namespace AbcDConjecture.ABC.Zero

open MvPolynomial

variable {σ K : Type*} [Field K]
local notation "R" => MvPolynomial σ K

private theorem root_of_pderiv (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f : R) (h : ∀ i : σ, pderiv i f = 0) :
    ∃ g : R, g ^ p = f := by
  apply RingHom.mem_range (f := frobenius R p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i : σ) : p ∣ m i := by
    by_cases rz : m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (fun q : R => q.coeff (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel rz, ← Nat.cast_add_one] at t
    have val : (m - Finsupp.single i 1 : σ →₀ ℕ) i + 1 = m i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  let n := m.mapRange (· / p) (Nat.zero_div p)
  have he : p • n = m := by
    ext i
    rw [Finsupp.nsmul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Nat.mul_div_cancel' (dvd i)
  obtain ⟨c, hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c ^ p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c, by rw [frobenius_def, monomial_pow, he, hc]⟩

/-- Over a perfect field of positive characteristic, a polynomial killed
by derivations framing the tangent space at zero is a p-th power. -/
public theorem root_of_frame [Finite σ] [DecidableEq σ]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D : σ → Derivation K R R)
    (hD : ∀ i j, constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f : R) (h : ∀ i : σ, D i f = 0) :
    ∃ g : R, g ^ p = f := by
  let _ := Fintype.ofFinite σ
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn : M.det ≠ 0 := by
    have e : constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero, RingHom.map_det, e, Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j, M.adjugate i j • D j
  have hap (g : R) : L g = ∑ j, M.adjugate i j * D j g := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, Derivation.smul_apply, smul_eq_mul]
  have he : L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate * M) i j = _
    rw [M.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Derivation.smul_apply,
      pderiv_X, Pi.single_apply]
    simp [eq_comm]
  have hz : L f = 0 := by simp [hap, h]
  rw [he, Derivation.smul_apply, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn

end AbcDConjecture.ABC.Zero
