/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Probes
public import AbcDConjecture.ABC.Certificate
public import AbcDConjecture.Vojta.Unbounded.FieldTerms

/-!
# Finite obstruction for lists over number fields

The finite obstruction uses an explicit scale `ABC.Scale` (degrees, radii, savings, list lengths
and separations) and a Witt length of at least `10⁶`.

Each integral input may lie in a different number field, with its own field cost and unbounded
degree. House bounds are measured directly by `B_u`, and probes and reductions share a common
field.

* `K` need not be totally imaginary.
* Reduction is given by a ring map to the Witt ring, without an unramifiedness hypothesis.
* Alternative row blocks are disjoint from the first. The required rank follows from the bounds.
* Uniform polynomial growth allows arbitrarily large `T`.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.FiniteObstruction

open NumberField Filter AbcDConjecture.ABC AbcDConjecture.ABC.Witt

/-- Polynomial certificates for the finite obstruction. -/
def Certified (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* W p s (ZMod p)) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => red (z i x))
      (fun i l => (d.probe i l).map (W.base.comp red))
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (s - 1))
      (σ.rho * T * (p : ℝ) ^ (s - 1))

/-- Possibility of probes with polynomial certificates and a local saving. -/
def GivesProbes (σ : Scale) (s : ℕ) [NeZero s] {Axis K : Type} [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
          Certified σ s z T d red

/-- The incompatibility at fixed choices of parameters. -/
def NoList (σ : Scale) (s : ℕ) [NeZero s] (u : ℝ) (k : ℕ) (Axis : Type) : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (z : Fin σ.N → Axis → 𝓞 K) (H : Fin σ.N → ℝ),
    (∀ i j, i < j → σ.separation * H i ≤ H j) →
    (∀ i, ∃ (L : Type) (_ : Field L) (_ : NumberField L)
      (f : 𝓞 L →+* 𝓞 K) (y : Axis → 𝓞 L),
      (∀ x, f (y x) = z i x) ∧
      (∀ x (v : InfinitePlace L), v (y x : L) ≤ Real.exp (2 * H i / k)) ∧
      C * cost u L ≤ H i) →
    ¬ GivesProbes σ s z H

/-- For the finite obstruction the local saving rate, degree and radius factors in `S` are
independent of the digit parameter `k`; all are independent of the number of channels and the
list length. -/
def ListObstruction : Prop :=
  ∀ (s : ℕ) [NeZero s], 10 ^ 6 ≤ s →
    ∀ u : ℝ, 0 < u →
      ∀ᶠ S : ℝ in atTop, ∀ᶠ k : ℕ in atTop,
        ∀ (Axis : Type) [Fintype Axis] [DecidableEq Axis] [Nonempty Axis] (n₀ : ℕ),
          ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧ NoList σ s u k Axis

end AbcDConjecture.Vojta.Unbounded.LinearForms.FiniteObstruction
