/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.Increments
public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.FrobeniusExtraction
public import AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer.TransferCriterion

/-!
# Negative twists on target Witt jets

A single polynomial in the Witt slots of the pilot coordinates `t` admits an expression in each of
finitely many generic frames: a Jacobian factor times a log-slot polynomial with coefficients of
small degree in a fixed list of rational functions `S`.

The polynomial represents a power of the inverse log canonical bundle up to a small error. The
chart expressions agree on every lift of the finite-type coordinate ring `k[S]` in the
ultraproduct, not just at the generic point.

The low-index exception is a polynomial in the pilot coordinates alone.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer
open AbcDConjecture.ABC.Witt Filter MvPolynomial

variable {k F I A : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I]

/-- An index exception for the pilot `P` with characteristic-zero and component representatives.
Avoiding the first in an independent extension implies avoiding the second, which gives a
nonzero low-order translated coefficient of `P`. -/
structure IndexException (U : UltraDatum k) (m : ℕ)
    (P : ∀ i, WP I (m + 1) (U.k' i)) where
  q : MvPolynomial I k
  hq : q ≠ 0
  q' : ∀ i, MvPolynomial I (U.k' i)
  avoids {G : Type} [Field G] [Algebra k G] (E : ExtensionDatum U G)
    (hind : E.Independent) (x : I → G) (hx : aeval x q ≠ 0) :
    ∀ᶠ i in U.u, aeval (E.red i ∘ x) (q' i) ≠ 0
  low : ∀ᶠ i in U.u,
    ∀ {R : Type} [CommRing R] [IsDomain R] [Algebra (U.k' i) R]
      (z : I → W (U.p i) (m+1) R), aeval (fun j => W.base (z j)) (q' i) ≠ 0 →
      ∃ (a : I → W (U.p i) (m+1) (U.k' i)) (d : ℕ), d < U.p i ^ m ∧
        waeval z ((move (P i) a).coeff d) ≠ 0

/-- Functions needed by the chart identities are among the allowed
denominators. -/
structure Covers (X : TargetData k F I A) (S : Finset F) : Prop where
  pilot : ∀ j, X.t j ∈ S
  chart : ∀ a j, X.f a j ∈ S
  inv : ∀ a j, (X.f a j)⁻¹ ∈ S
  jac : ∀ a, X.jac a ∈ S
  jac_inv : ∀ a, (X.jac a)⁻¹ ∈ S

/-- Witt chart certificates for length m+1. Scale D = T p^m; base
coefficients cost ≤ D/B. The other degrees are O(p^m), not necessarily
small. -/
structure Certificate (X : TargetData k F I A) (S : Finset F) (B m T : ℕ)
    (U : UltraDatum k)
    (κ : k →+* Ultrafield U.u (fun i => W (U.p i) (m + 1) (U.k' i))) where
  P : ∀ i, WP I (m+1) (U.k' i)
  index : IndexException U m P
  Q : ∀ i, A → MvPolynomial (↥S ⊕ (I × Fin (m+1))) (U.k' i)
  C : ℕ
  degree : ∀ᶠ i in U.u, Deg (wt (U.p i)) (↑(C * U.p i ^ m)) (P i)
  cost : ∀ᶠ i in U.u, ∀ a d, d ∈ (Q i a).support →
    B * Finsupp.weight (Sum.elim (fun _ => 1) (fun _ => 0)) d ≤ T * U.p i ^ m ∧
    Finsupp.weight (Sum.elim (fun _ => 0) (fun j => U.p i ^ j.2.val)) d ≤ C * U.p i ^ m
  identity (R : U.I → Type) [∀ i, CommRing (R i)] [∀ i, Algebra (U.k' i) (R i)]
    (r : ∀ i, F → W (U.p i) (m+1) (R i))
    (S' : Subalgebra k F) (hS : ↑S ⊆ (S' : Set F))
    (φ : S' →+* Ultrafield U.u (fun i => W (U.p i) (m+1) (R i)))
    (hcomm : ∀ x, φ (algebraMap k S' x) =
      Ultrafield.map (fun i => W.map (algebraMap (U.k' i) (R i))) (κ x))
    (hφ : ∀ x : S', Ultrafield.mk (fun i => r i x) = φ x) :
    ∀ᶠ i in U.u, ∀ a,
      W.base (r i (X.jac a)) ^ (T * U.p i ^ m) * waeval (r i ∘ X.t) (P i) =
        aeval (Sum.elim (fun x : ↥S => W.base (r i x))
          (fun j : I × Fin (m+1) =>
            (W.teich (W.base (r i ((X.f a j.1)⁻¹))) * r i (X.f a j.1)).slot j.2))
          (Q i a)

/-- Existence, stated uniformly for the scalar lifts κ. -/
def TwistCertificateTheorem : Prop :=
  ∀ {k F I A : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
    (X : TargetData k F I A),
    ∃ S : Finset F, Covers X S ∧
      ∀ B : ℕ, ∃ m : ℕ, 0 < m ∧
      ∀ᶠ T in atTop, ∀ U κ, Nonempty (Certificate X S B m T U κ)

end AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer
