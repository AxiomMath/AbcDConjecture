/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
public import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport

/-!
# Algebraic Hermite transport

A horizontal polynomial curve admits forward and return transports between its values on an
integral grid and on a grid with an algebraic shift.

Basis changes act separately at each grid node, where the packet is repeated. Scalar multiplication
clears the shift denominator and gives a linear height bound in the house of the fraction data.
Only the shifted variable contributes.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite

open Polynomial Filter NumberField HorizontalPacket
open AbcDConjecture.LinearAlgebra AbcDConjecture.ABC.Decoder

/-- Number of nodes in degree `D`. -/
def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊

/-- Number of copies at each node. -/
def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊

/-- Transport with algebraic shift. -/
def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)

end AbcDConjecture.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
