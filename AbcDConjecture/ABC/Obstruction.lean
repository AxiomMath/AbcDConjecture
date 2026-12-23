/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Seed
public import AbcDConjecture.ABC.Probes
public import AbcDConjecture.ABC.Certificate

/-!
# The finite obstruction

The parameters include `k ≥ exp (S ^ 225)` and the Witt length `s ≥ 10^6`. The obstruction allows
any number field, arbitrary reductions into `𝔽_p` at sufficiently large primes, and arbitrarily
large `T`. The alternative row blocks range over all blocks disjoint from the first.
-/

@[expose] public section

namespace AbcDConjecture.ABC
open NumberField Filter

/-- Polynomial certificates as in Theorem 'Finite obstruction' (iii). -/
def Seed.Certified {σ : Scale} (seed : Seed σ) {K : Type} [Field K] [NumberField K]
    (T : ℕ) (d : ProbeData K σ) {p : ℕ} [Fact p.Prime]
    (red : 𝓞 K →+* ZMod p) : Prop :=
  ∀ target : Fin σ.N,
    HasCert
      (fun i x => (seed.z i x : Witt.W p seed.s (ZMod p)))
      (fun i l => (d.probe i l).map red)
      d.first target
      (σ.Cstar * T * (p : ℝ) ^ (seed.s - 1))
      (σ.rho * T * (p : ℝ) ^ (seed.s - 1))

/-- Possibility of probes with polynomial certificates and a local saving. -/
def Seed.GivesProbes {σ : Scale} (seed : Seed σ) (K : Type) [Field K] [NumberField K] :
    Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : ProbeData K σ,
      (∀ i, d.h i = T * seed.H i) ∧
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
          seed.Certified T d red

/-- Finite obstruction. -/
def FiniteObstruction : Prop :=
  ∀ (σ : Scale) (seed : Seed σ) (K : Type) [Field K] [NumberField K],
    ¬ seed.GivesProbes K

end AbcDConjecture.ABC
