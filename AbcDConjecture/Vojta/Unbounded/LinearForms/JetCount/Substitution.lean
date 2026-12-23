/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Divisibility
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Exponents
public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.SharedFactors
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
import AbcDConjecture.ABC.Witt.Bounds
import AbcDConjecture.ABC.Witt.Eval
import AbcDConjecture.ABC.Witt.Ops
import AbcDConjecture.ABC.Witt.WeightsBasic
import AbcDConjecture.Vojta.Geometry.WittTransition.Filtration
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic

/-!
# Substitution bounds

The Witt extension of an energy filtration handles shifted energy under frame
and share substitutions. The weighted degree and order estimates use the slot bounds
`WDeg` and `WLow`.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount

open AbcDConjecture.ABC.Witt AbcDConjecture.Vojta.Geometry.Jacobian MvPolynomial

variable {α R : Type} {s p E : ℕ} [Fact p.Prime] [CommRing R]
  {d : ℝ} {f : WP α s R}

section

variable [CharP R p]

def degFil (w : α → ℝ) : EnergyFiltration (MvPolynomial α R) where
  has := Deg w
  zero := Deg.zero
  weaken := Deg.mono
  add := Deg.add
  neg := Deg.neg
  one := Deg.one le_rfl
  mul := Deg.mul

def allowance : EnergyFiltration.Allowance where
  val j := ↑(2 * j - 1 : ℕ)
  nn := by norm_num
  mono := by intro i j h; rw [Nat.cast_le]; omega
  supadd := by intro i j; rw [← Nat.cast_add, Nat.cast_le]; omega

def F : EnergyFiltration (W p s (WP α s R)) :=
  (degFil (en p)).witt allowance

lemma F_wx (i : α) : (F (R := R) (p := p) (s := s)).has 0 (wx i) := by
  intro j
  rw [slot_wx, zero_add]
  exact Deg.X le_rfl

lemma F_waeval (hf : Deg (en p) d f)
    {x : α → W p s (WP α s R)} (hx : ∀ i, F.has 0 (x i)) :
    Deg (en p) d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  have h := hx i j
  rw [zero_add] at h
  exact h

/-- Frame pullback does not increase shifted energy. -/
public lemma en_pull [Fintype α] (m : Matrix α α (W p s R))
    (hf : Deg (en p) d f) : Deg (en p) d (pull m f) := by
  refine F_waeval hf fun i => F.sum fun j _ => ?_
  dsimp only
  rw [← zero_add (0 : ℝ), Matrix.map_apply]
  refine F.mul ?_ (F_wx j)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))

/-- Share substitution does not increase shifted energy. -/
public lemma en_share [DecidableEq α] (i : α) (r : α → ℕ)
    (hf : Deg (en p) d f) : Deg (en p) d (share p i r f) := by
  refine F_waeval hf fun j => ?_
  rw [← zero_add (0 : ℝ)]
  apply F.mul
  · simpa only [mul_zero] using F.pow (F_wx (p := p) (s := s) (R := R) i) (r j)
  · split
    · exact F.one
    · exact F_wx j

end

variable [DecidableEq α]

/-- Multiplicities bounded by `E` increase the weight bound by at most `E + 1`. -/
public lemma wt_share (i : α) {r : α → ℕ} (hr : ∀ j, r j ≤ E)
    (hf : Deg (wt p) d f) : Deg (wt p) ((E + 1) * d) (share p i r f) := by
  have h : Deg (scaledWt p (fun _ => E + 1)) ((E + 1) * d) f :=
    hf.scaled (by positivity)
  refine h.waeval_scaled fun j => WDeg.mul ((WDeg.wx.pow _).mono ?_) ?_
  · rw [mul_one]
    exact Nat.cast_le.mpr (hr j)
  · split
    · exact WDeg.one.mono zero_le_one
    · exact WDeg.wx

/-- Transfer a lower weight bound to the shared row. -/
public lemma low_share (i : α) {r : α → ℕ}
    (hf : Low (scaledWt p (fun j => r j)) d f) :
    Low (scaledWt p (fun j => if j = i then 1 else 0)) d (share p i r f) := by
  let v : α → ℝ := fun j => if j = i then 1 else 0
  refine hf.waeval_scaled fun j => ?_
  rw [← add_zero ((r j : ℕ) : ℝ)]
  apply WLow.mul
  · have : (r j : ℝ) = r j * v i := by simp [v]
    rw [this]
    exact WLow.wx_scaled.pow _
  · split
    · exact WLow.one
    · rename_i hj
      have : v j = 0 := ite_eq_right hj
      change WLow (scaledWt p v) 0 (wx (R := R) (s := s) (p := p) j)
      rw [← this]
      exact WLow.wx_scaled

end AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount
