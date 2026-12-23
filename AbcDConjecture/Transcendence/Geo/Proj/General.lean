/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Choosing general coefficients

A filter corresponding to nonempty Zariski open conditions on affine space.
A general linear combination avoids vanishing if at least one coefficient
is nonvanishing there.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory MvPolynomial Filter

namespace AlgebraicGeometry

variable {ι K : Type} [Field K]

/-- Filter on tuples of field elements given by nonempty open conditions
(as opens in affine space). Proper over an infinite field. -/
def generalCoefficients (ι K : Type) [Field K] : Filter (ι → K) where
  sets := {s | ∃ p : MvPolynomial ι K, p ≠ 0 ∧ ∀ c, eval c p ≠ 0 → c ∈ s}
  univ_sets := ⟨1, one_ne_zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨p, hp, h⟩ e => ⟨p, hp, fun c hc => e (h c hc)⟩
  inter_sets := fun ⟨p, hp, h⟩ ⟨q, hq, k⟩ =>
    ⟨p*q, mul_ne_zero hp hq, fun c hc => by
      rw [map_mul, mul_ne_zero_iff] at hc
      exact ⟨h c hc.1, k c hc.2⟩⟩

instance [Infinite K] : (generalCoefficients ι K).NeBot := by
  constructor
  intro h
  obtain ⟨p, hp, he⟩ : ∀ᶠ _ in generalCoefficients ι K, False := by simp [h]
  exact hp (MvPolynomial.funext fun c => by rw [map_zero]; exact not_ne_iff.mp (he c))

/-- A tuple of general coefficients maps into every nonempty open
(equivalently converges to every point). -/
theorem tendsto_eval_support (x : Sp (MvPolynomial ι K)) :
    Tendsto (fun c => (Sp.pt (eval c)).support) (generalCoefficients ι K) (nhds x) := by
  intro U hU
  obtain ⟨_, ⟨p, rfl⟩, hx, hp⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hU
  refine ⟨p, fun e => (PrimeSpectrum.mem_basicOpen p x).mp hx (e.symm ▸ Ideal.zero_mem _),
    fun c hc => hp ((PrimeSpectrum.mem_basicOpen p _).mpr ?_)⟩
  exact fun h => h (isUnit_iff_ne_zero.mpr hc)

end AlgebraicGeometry

end AbcDConjecture
