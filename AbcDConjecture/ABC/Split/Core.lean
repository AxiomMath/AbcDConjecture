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
public import AbcDConjecture.Transcendence.Shared.MvPolynomial.Hasse
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Weight

/-!
# Polynomials in Witt and ordinary variables

Each input coordinate has a Witt variable `Z` and an ordinary variable `t`. The polynomials in `t`
have coefficients depending on `Z`. Product jets truncate the two sets of expansion coefficients
separately at each point.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC.Split

open AbcDConjecture.ABC.Witt MvPolynomial

/-- Polynomials in ordinary variables with coefficients scalar polynomials
on Witt vectors. -/
abbrev Mixed (σ : Type*) (s : ℕ) (K : Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)

variable {p s : ℕ} {σ K : Type*} [CommRing K]

/-- Regard an ordinary polynomial as independent of the Witt variables. -/
def ordinary : MvPolynomial σ K →+* Mixed σ s K := map C

/-- Translate the ordinary variables. -/
def ordShift (x : σ → K) : Mixed σ s K →ₐ[WP σ s K] Mixed σ s K :=
  translate (C ∘ x)

/-- Degree bound in the Witt variables. -/
def WittDeg (p : ℕ) (D : ℝ) (f : Mixed σ s K) : Prop :=
  ∀ m, Deg (wt p) D (f.coeff m)

/-- Rectangular truncation: product jets on the Witt side at `z`, on
the ordinary side around zero. -/
def Rect [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ)
    (f g : Mixed σ s K) : Prop :=
  ∀ m : σ →₀ ℕ, m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)

theorem coeff_ordinary (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (ordinary f : Mixed σ s K).coeff m = C (f.coeff m) :=
  coeff_map ..

theorem ordinary_monomial (m : σ →₀ ℕ) (a : K) :
    (ordinary (monomial m a) : Mixed σ s K) = monomial m (C a) :=
  map_monomial ..

theorem ordinary_translate (f : MvPolynomial σ K) (x : σ → K) :
    (ordinary (translate x f) : Mixed σ s K) = ordShift x (ordinary f) :=
  map_translate ..

theorem totalDegree_ordinary (f : MvPolynomial σ K) :
    (ordinary f : Mixed σ s K).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset ..)

theorem ordShift_C (x : σ → K) (f : WP σ s K) :
    ordShift x (C f) = C f :=
  translate_C ..

theorem ordShift_X (x : σ → K) (i : σ) :
    ordShift x (X i : Mixed σ s K) = C (C (x i)) + X i :=
  translate_X ..

end AbcDConjecture.ABC.Split
