/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight

/-!
# Witt variables and Witt jets

A scalar polynomial on `σ` many Witt vectors of length `s` is a multivariate
polynomial with slots indexed by `σ × Fin s`. The slot weights give degree
bounds on polynomials and a filtration on jets after translation.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC.Witt

open MvPolynomial

/-- Scalar polynomials on a tuple of Witt vectors. -/
abbrev WP (σ : Type*) (s : ℕ) (R : Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R

variable {p s : ℕ} {σ τ R A : Type*} [CommRing R] [CommRing A]

/-- Weight of a slot of a Witt variable. -/
def wt (p : ℕ) (i : σ × Fin s) : ℝ := (p : ℝ) ^ i.2.val

/-- Slot weight scaled by a factor depending on the variable. -/
def scaledWt (p : ℕ) (v : σ → ℝ) (i : σ × Fin s) : ℝ :=
  v i.1 * wt p i

/-- The energy of a slot is its index times its weight. -/
def energy (p : ℕ) (i : σ × Fin s) : ℝ :=
  (i.2.val : ℝ) * wt p i

/-- Evaluate a scalar polynomial at a tuple of Witt vectors. -/
def waeval [Algebra R A] (x : σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2

/-- Witt variable with the given index. -/
def wx (i : σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i, j)

/-- Weighted degree bound on every slot of a Witt vector of polynomials. -/
def WDeg (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (d * (p : ℝ) ^ j.val) (x.slot j)

/-- Lower bound on monomial weights in every slot. -/
def WLow (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Low w (d * (p : ℝ) ^ j.val) (x.slot j)

/-- Weighted homogeneity of each slot. -/
def WHomog (w : τ → ℝ) (d : ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Homog w (d * (p : ℝ) ^ j.val) (x.slot j)

/-- Slot `j` has weighted degree at most `j * p ^ j`. -/
def WEnergy (w : τ → ℝ) (x : W p s (MvPolynomial τ R)) : Prop :=
  ∀ j : Fin s, Deg w (j.val * (p : ℝ) ^ j.val) (x.slot j)

variable [Fact p.Prime]

/-- Translate by a tuple of Witt vectors. -/
def shift (z : σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i) + wx i

/-- Equality of Witt jets through weight `d` at `z`. -/
def Jet (z : σ → W p s R) (d : ℝ) (f g : WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))

variable (p) in
/-- Formal translation with increment variables on the left. -/
def coadd : WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i) + W.map (rename Sum.inl) (wx i)

variable (p) in
/-- The invariant derivative extracts a coefficient in the increment variables. -/
def invDeriv (m : σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap

/-- Evaluate a polynomial with Witt coefficients at the Witt variables. -/
def expandW : MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx

end AbcDConjecture.ABC.Witt
