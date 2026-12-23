/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.ProjectiveChart
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Constructions

/-! # Regular projective maps given locally by polynomial tuples -/

@[expose] public section

namespace AbcDConjecture.EntireImages

/-- A map on `S` is expressed locally by a basepoint-free polynomial tuple in source-chart
coordinates. Values of the ambient function outside `S` are irrelevant. -/
def IsChartRegularOn {K ι κ : Type*} [NontriviallyNormedField K]
    (g : Projectivization K (ι → K) → Projectivization K (κ → K))
    (S : Set (Projectivization K (ι → K))) : Prop :=
  ∀ p ∈ S, ∃ (c : ι) (U : Set (ι → K)) (P : κ → MvPolynomial ι K),
    p.rep c ≠ 0 ∧ IsOpen U ∧ (fun i ↦ Green.ratio id c i p) ∈ U ∧
      ∀ q ∈ S, q.rep c ≠ 0 → (fun i ↦ Green.ratio id c i q) ∈ U →
        ∃ hv : (fun j ↦ MvPolynomial.eval (fun i ↦ Green.ratio id c i q) (P j)) ≠ 0,
          g q = Projectivization.mk K _ hv

end AbcDConjecture.EntireImages
