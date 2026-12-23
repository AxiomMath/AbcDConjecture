/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Bounds
public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Ops
public import AbcDConjecture.ABC.Witt.Translate
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight
public import AbcDConjecture.ABC.Witt.WeightsCoeffL
import AbcDConjecture.ABC.Witt.Eval
import AbcDConjecture.ABC.Witt.WeightsBasic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Weight

/-!
# Translation bounds

Translation by a formal increment respects the grading. The invariant derivatives, its
coefficients, change weight bounds accordingly; in particular a derivative lowers the index of a
jet by at most its weight.
-/

public section
namespace AbcDConjecture.ABC.Witt
open MvPolynomial

variable {σ R : Type*} [CommRing R] {p s : ℕ} [Fact p.Prime]
variable {f g : WP σ s R} {d : ℝ}

omit [Fact p.Prime] in
private theorem scaledWt_one : scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]

section
variable {v : σ → ℝ}

local notation "w" => scaledWt p v

private theorem coadd_aux (i : σ) :
    WHomog (Sum.elim w w) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map, slot_wx, rename_X] <;> exact Homog.X rfl

theorem Deg.coadd_scaled (hf : Deg w d f) :
    Deg (Sum.elim w w) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg

theorem Low.coadd_scaled (hf : Low w d f) :
    Low (Sum.elim w w) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low

theorem High.coadd_scaled (hf : High w d f) :
    High (Sum.elim w w) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low

theorem Homog.coadd_scaled (hf : Homog w d f) :
    Homog (Sum.elim w w) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i

theorem Deg.invDeriv_scaled (hf : Deg w d f) (m : σ × Fin s →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

theorem Low.invDeriv_scaled (hf : Low w d f) (m : σ × Fin s →₀ ℕ) :
    Low w (d - Finsupp.weight w m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

theorem High.invDeriv_scaled (hf : High w d f) (m : σ × Fin s →₀ ℕ) :
    High w (d - Finsupp.weight w m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

theorem Homog.invDeriv_scaled (hf : Homog w d f) (m : σ × Fin s →₀ ℕ) :
    Homog w (d - Finsupp.weight w m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m

end

protected theorem Deg.invDeriv (hf : Deg (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one] at hf ⊢
  exact hf.invDeriv_scaled m

protected theorem Low.invDeriv (hf : Low (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one] at hf ⊢
  exact hf.invDeriv_scaled m

protected theorem High.invDeriv (hf : High (wt p) d f) (m : σ × Fin s →₀ ℕ) :
    High (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one] at hf ⊢
  exact hf.invDeriv_scaled m

protected theorem Jet.invDeriv {z : σ → W p s R} (h : Jet z d f g)
    (m : σ × Fin s →₀ ℕ) :
    Jet z (d - Finsupp.weight (wt p) m) (invDeriv p m f) (invDeriv p m g) := by
  rw [Jet, ← map_sub, shift_invDeriv]
  exact High.invDeriv h m

end AbcDConjecture.ABC.Witt
