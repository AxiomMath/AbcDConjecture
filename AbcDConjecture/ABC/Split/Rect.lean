/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Split.Core
public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Weight
import AbcDConjecture.ABC.Witt.JetBasic
import AbcDConjecture.ABC.Witt.WeightsBasic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Bounds in Witt variables and product jets

`totalDegree` bounds the ordinary variables and `WittDeg` bounds the Witt variables. `Rect`
expresses equality on product jets, a congruence compatible with addition and multiplication. EOF
-/

public section

namespace AbcDConjecture.ABC.Split

open AbcDConjecture.ABC.Witt MvPolynomial

variable {σ K : Type*} {p s : ℕ} [CommRing K]
variable {f g u v : Mixed σ s K} {d e : ℝ} {a b : WP σ s K}

theorem WittDeg.mono (hf : WittDeg p d f) (h : d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h

theorem WittDeg.zero : WittDeg p d (0 : Mixed σ s K) := by
  intro m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact Deg.zero

theorem WittDeg.add (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f + g) := by
  intro m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (hf m).add (hg m)

theorem WittDeg.sub (hf : WittDeg p d f) (hg : WittDeg p d g) : WittDeg p d (f - g) := by
  intro m
  rw [coeff_sub]
  exact (hf m).sub (hg m)

theorem WittDeg.mul (hf : WittDeg p d f) (hg : WittDeg p e g) :
    WittDeg p (d + e) (f * g) := by
  classical
  intro m
  rw [coeff_mul]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)

theorem WittDeg.C (ha : Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  change Deg (wt p) d (AddMonoidAlgebra.coeff (MvPolynomial.C a : Mixed σ s K) m)
  rw [coeff_C]
  split
  · exact ha
  · exact Deg.zero

theorem WittDeg.one : WittDeg p 0 (1 : Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)

theorem WittDeg.X (i : σ) : WittDeg p 0 (X i : Mixed σ s K) := by
  classical
  intro m
  change Deg (wt p) 0 (AddMonoidAlgebra.coeff (MvPolynomial.X i : Mixed σ s K) m)
  rw [coeff_X]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero

theorem WittDeg.ordinary (q : MvPolynomial σ K) :
    WittDeg p 0 (ordinary q : Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl

variable [Fact p.Prime] {z : σ → W p s K} {J : ℕ}

@[refl] theorem Rect.refl (f : Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _

@[symm] theorem Rect.symm (h : Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm

theorem Rect.trans (h : Rect z d J f g) (h' : Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)

theorem Rect.C (h : Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  change Jet z d (AddMonoidAlgebra.coeff (MvPolynomial.C a : Mixed σ s K) m)
    (AddMonoidAlgebra.coeff (MvPolynomial.C b : Mixed σ s K) m)
  rw [coeff_C, coeff_C]
  split
  · exact h
  · exact .refl _

theorem Rect.add (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f + u) (g + v) := by
  intro m hm
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Finsupp.add_apply]
  exact (h m hm).add (h' m hm)

theorem Rect.mul (h : Rect z d J f g) (h' : Rect z d J u v) :
    Rect z d J (f * u) (g * v) := by
  classical
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Jet.sum
  rintro ⟨k, l⟩ hkl
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))

theorem Rect.mul_right (h : Rect z d J f g) (u : Mixed σ s K) :
    Rect z d J (f * u) (g * u) :=
  h.mul (.refl u)

end AbcDConjecture.ABC.Split
