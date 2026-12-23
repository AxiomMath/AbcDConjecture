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
public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction
public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion
public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Positivity.Basic

/-!
# Pullback and symbol for Witt jets

On each source chart, a Witt lift takes field elements to ultraproducts of Witt vectors whose
slots are polynomials in velocity variables. Twists and bounds are expressed by coefficient
conditions against fixed chart generators.

## Main definitions

* `Jets.Lifts`: chartwise Witt lifts compatible with a fixed scalar lift and satisfying growth
  bounds on regular functions and normalized monomials.
* `Jets.Witness`: nonvanishing and coefficient bounds for a polynomial in the lifts yield
  nonzero cotangent tensors with controlled twist, degree, and coefficient loss.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.Jets

open Filter MvPolynomial AbcDConjecture.ABC.Witt
open KaehlerDifferential Module

variable {k : Type} [Field k] {U : UltraDatum k}
variable {G : Type} [Field G] [Algebra k G]

/-- The positive slots of a Witt vector of length `s`. -/
abbrev Slots (s : ℕ) := {j : Fin s // 0 < j.val}

/-- Polynomials in one velocity variable for each positive Witt slot and each chart index. -/
abbrev Vel (E : ExtensionDatum U G) (J : Type) (s : ℕ) (i : U.I) :=
  MvPolynomial (Slots s × J) (E.G' i)

variable {J B : Type} {s : ℕ} {E : ExtensionDatum U G}

/-- Velocity energy. -/
def Ewt (p : ℕ) (t : Slots s × J) : ℝ :=
  (t.1.val.val : ℝ) * (p : ℝ) ^ t.1.val.val

/-- Velocity energy increases strictly with the slot index. -/
lemma strictMono_energy (p : ℕ) [Fact p.Prime] :
    StrictMono (fun n : ℕ => (n : ℝ) * (p : ℝ)^n) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  exact fun _ _ h => mul_lt_mul (by exact_mod_cast h) (pow_le_pow_right₀ hp.le h.le)
    (pow_pos (zero_lt_one.trans hp) _) (by positivity)

/-- All velocity coefficients of Witt slot j have complexity O(p^j). -/
def Good (A : Subalgebra k G)
    (w : ∀ i, W (U.p i) s (Vel E J s i)) : Prop :=
  ∀ j : Fin s, E.CostAll A (fun i => U.p i ^ j.val)
    (fun i => Set.range (fun d => ((w i).slot j).coeff d))

variable [NeZero s]

/-- Witt lifts on a list of charts, compatible with a fixed scalar lift and satisfying two growth
bounds. -/
structure Lifts (E : ExtensionDatum U G) [Fintype J] (chart : B → Chart k G J)
    (const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))) where
  lift : B → G →+* Ultrafield U.u (fun i => W (U.p i) s (Vel E J s i))
  base (b : B) (g : G) :
    ∀ᶠ i in U.u, W.base ((lift b g).rep i) = C (E.red i g)
  comm (b : B) (a : k) :
    ∀ᶠ i in U.u, (lift b (algebraMap k G a)).rep i =
      W.map (algebraMap (U.k' i) _) ((const a).rep i)
  good (b : B) (g : G) (hg : g ∈ (chart b).R) : Good (chart b).R (lift b g).rep

  log (b : B) (g : G) (hg : ∃ u : G, u ≠ 0 ∧ u ∈ (chart b).R ∧ u⁻¹ ∈ (chart b).R ∧
      ∃ e : J → ℕ, g = u * ∏ j, (chart b).x j ^ e j) :
    Good (chart b).R fun i => W.teich (C ((E.red i g)⁻¹)) * (lift b g).rep i

variable [Fintype J] {chart : B → Chart k G J}
variable {const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))}

/-- Symbol extraction property of lifts. -/
def Witness (H : Lifts E chart const) : Prop :=
  ∀ (I : Type) [Fintype I] (t : I → G) (pilot : ∀ i, WP I s (U.k' i))
    (N q : ℕ) (_ : q > 0) (h : B → G),
    let P := fun i => U.p i ^ (s - 1)
    let Q : B → ∀ i, Vel E J s i :=
      fun b i => waeval (fun a => (H.lift b (t a)).rep i) (pilot i)
    (∀ᶠ i in U.u, Deg (energy (U.p i)) ((N * P i : ℕ) : ℝ) (pilot i)) →
    (∃ b, ∀ᶠ i in U.u, Q b i ≠ 0) →
    (∀ b, E.CostAll (chart b).R P (fun i => Set.range (fun d =>
       E.red i (h b) ^ (q * P i) * (Q b i).coeff d))) →
    ∀ e : Basis J G Ω[G⁄k],
      ∃ loss : Finset G, ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ R : MvPolynomial (Slots s × J) G,
        R ≠ 0 ∧ R.totalDegree ≤ N * T ∧
        ∀ b d, h b ^ T * (inBasis e (chart b).b R).coeff d ∈
          Submodule.span (chart b).R (loss : Set G)

/-- A scalar lift reduces in the base Witt slot to the original scalar inclusion. -/
def IsLift (const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))) : Prop :=
  ∀ a, Ultrafield.map (fun _ => W.base) (const a) = U.incl a

/-- Witt jets on source charts, with scalar lifting. -/
structure Claim : Prop where
  scalar {k : Type} [Field k] [CharZero k] (U : UltraDatum k) (s : ℕ) [NeZero s] :
    ∃ const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i)), IsLift const
  jets {k : Type} [Field k] {U : UltraDatum k}
    {G J B : Type} [Field G] [Algebra k G] [Fintype J] [Fintype B]
    {s : ℕ} [NeZero s]
    {const : k →+* Ultrafield U.u (fun i => W (U.p i) s (U.k' i))}
    {E : ExtensionDatum U G} :
    IsLift const → E.GoodExtraction →
    ∀ chart : B → Chart k G J, ∃ H : Lifts E chart const, Witness H

end AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.Jets
