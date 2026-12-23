/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.MarkedPrimes
public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.EssentialFiniteness

/-!
# Packing up the conjugate sequences

A `Witness` packages the evaluation of a function field and its conjugates in an
ultraproduct of number fields. On the invariant subfield, evaluation lands in the
ultraproduct of rational fields.
-/

@[expose] public section

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

open Filter

/-- Test the values of the functions under every conjugate, together with all pairwise
differences of the conjugate values of each function. -/
def tests {G I K : Type} [Sub K] (x : G → I → K) :
    G × I ⊕ G × G × I → K
  | .inl (g, j) => x g j
  | .inr (g, h, j) => x g j - x h j

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]

/-- An enlargement `E` of a function field `K` containing all conjugate evaluations in an
ultraproduct, with height control and a marker in the invariant subfield `L`. -/
structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  /-- The coordinate number fields containing the conjugate evaluations. -/
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  /-- The finite group acting on the enlargement. -/
  G : Type
  [group : Group G]
  [fin : Fintype G]
  /-- The embeddings giving the conjugates at each coordinate. -/
  emb : G → ∀ i, F i →+* N i
  /-- The sequence of positive integers marking places where the tests fail to be units. -/
  r : ι → ℕ
  r_pos (i) : 0 < r i
  marks (i) : Marks (r i) (tests (fun g j => emb g i (eval (x j) i)))
  /-- The field containing the conjugate copies of `K`. -/
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  /-- The embedding of the enlargement into the ultraproduct of number fields. -/
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, NumberField.absLogHeight₁ ((φ z).rep i) ≤ C * H i
  /-- The conjugate embeddings of the function field into the enlargement. -/
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  /-- The fixed field of the action of `G` on `E`. -/
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  rat (z : L) : ∃ q : ι → ℚ, Ultrafield.mk (fun i => (q i : N i)) = φ (algebraMap L E z)
  /-- The invariant element represented by the sequence of markers. -/
  t : L
  marker : Ultrafield.mk (fun i => (r i : N i)) = φ (algebraMap L E t)

attribute [instance] Witness.fieldN Witness.nfN Witness.group Witness.fin Witness.fieldE
  Witness.charE Witness.fgE Witness.act Witness.fieldL Witness.charL Witness.alg Witness.finite

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
