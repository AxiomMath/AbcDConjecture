/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.EssentialFiniteness

/-!
# Frobenius extraction from chart-wise coefficient bounds

For the reduction data `UltraDatum k` and `ExtensionDatum U G`, `GoodExtraction` asserts that each
power of an internal nonzero polynomial of controlled degree has a nonzero standard polynomial
extracted from it. Chart-wise Frobenius-scale cost bounds persist up to fixed finitely generated
module losses.

`ReductionPrinciple` is the target existence statement. Proofs in further files.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer

open Filter MvPolynomial

/-- Coefficient field packed into an ultraproduct of growing characteristic. -/
structure UltraDatum (k : Type) [Field k] where
  I : Type
  u : Ultrafilter I
  p : I → ℕ
  prime : ∀ i, Fact (p i).Prime
  large : Tendsto p u atTop
  k' : I → Type
  [fld : ∀ i, Field (k' i)]
  [charP : ∀ i, CharP (k' i) (p i)]
  [closed : ∀ i, IsAlgClosed (k' i)]
  incl : k →+* Ultrafield u k'

attribute [instance] UltraDatum.prime UltraDatum.fld UltraDatum.charP UltraDatum.closed

variable {k : Type} [Field k]

/-- A compatible reduction of a function field. -/
structure ExtensionDatum (U : UltraDatum k) (G : Type) [Field G] [Algebra k G] where
  G' : U.I → Type
  [fld : ∀ i, Field (G' i)]
  [alg : ∀ i, Algebra (U.k' i) (G' i)]
  [charP : ∀ i, CharP (G' i) (U.p i)]
  [closed : ∀ i, IsAlgClosed (G' i)]
  incl : G →+* Ultrafield U.u G'
  commutes (x : k) : incl (algebraMap k G x) =
    Ultrafield.map (fun i => algebraMap (U.k' i) (G' i)) (U.incl x)

attribute [instance] ExtensionDatum.fld ExtensionDatum.alg
  ExtensionDatum.charP ExtensionDatum.closed

variable {U : UltraDatum k} {G : Type} [Field G] [Algebra k G]

namespace ExtensionDatum
variable (E : ExtensionDatum U G)

/-- Linear disjointness of the two subfields. -/
def Independent : Prop :=
  letI := (Ultrafield.map (u := U.u) (fun i => algebraMap (U.k' i) (E.G' i))).toAlgebra
  ∀ (ι : Type) (x : ι → G), LinearIndependent k x →
    LinearIndependent (Ultrafield U.u U.k') (E.incl ∘ x)

/-- Reduce one element at index i. Only preserves operations almost everywhere.
The operations are genuine ring operations on `E.incl`. -/
def red (i : U.I) (g : G) : E.G' i :=
  (E.incl g).rep i

/-- Box filtration on E.G' i with respect to finite generators s (including 1). -/
def box (s : Finset G) (i : U.I) : Submodule (U.k' i) (E.G' i) :=
  Submodule.span _ (insert 1 (E.red i '' s))

/-- Uniform growth of sets of coefficients at a scale T: at most O(T) total degree
in some fixed tuple in A. -/
def CostAll (A : Subalgebra k G) (T : U.I → ℕ) (S : ∀ i, Set (E.G' i)) : Prop :=
  ∃ s : Finset G, ↑s ⊆ (A : Set G) ∧
    ∃ C : ℕ, ∀ᶠ i in U.u, ∀ x ∈ S i, x ∈ E.box s i ^ (C * T i)

end ExtensionDatum

/-- Pull a polynomial back along a matrix of linear forms. -/
def linSub {σ τ R : Type} [Fintype τ] [CommRing R] (M : Matrix σ τ R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial τ R :=
  aeval fun i => ∑ j, C (M i j) * X j

namespace ExtensionDatum

/-- Good Frobenius extraction property.

Let `R` be a virtually nonzero internal polynomial of degree at most `N * P` in reference
coordinates. In each chart `j`, the coefficients of `h^P * R` have uniform growth in `A` at scale
`P`. For each `n` there is a nonzero standard polynomial `R'` of degree at most `n * N` whose
coefficients multiplied by `h^n` lie in a finite `A`-module fixed for chart `j`, independently of
`n`. -/
def GoodExtraction (E : ExtensionDatum U G) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (J : Type)
    (A : J → Subalgebra k G) (h : J → G)
    (M : J → Matrix σ σ G) (_hM : ∀ j, IsUnit (M j))
    (m N : ℕ) (R : ∀ i, MvPolynomial σ (E.G' i)),
    let P := fun i => U.p i ^ m
    (∀ᶠ i in U.u, R i ≠ 0 ∧ (R i).totalDegree ≤ N * P i) →
    (∀ j, E.CostAll (A j) P (fun i => Set.range (fun b =>
      E.red i (h j) ^ P i * (linSub ((M j).map (E.red i)) (R i)).coeff b))) →
    ∃ s : J → Finset G, ∀ n : ℕ, ∃ R' : MvPolynomial σ G,
      R' ≠ 0 ∧ R'.totalDegree ≤ n * N ∧
      ∀ j b, h j ^ n * (linSub (M j) R').coeff b ∈ Submodule.span (A j) (s j : Set G)

end ExtensionDatum

/-- Target of the growth and extraction development. -/
def ReductionPrinciple : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
    ∃ U : UltraDatum k, ∀ (G : Type) [Field G] [Algebra k G] [Algebra.EssFiniteType k G],
      ∃ E : ExtensionDatum U G, E.Independent ∧ E.GoodExtraction

end AbcDConjecture.Vojta.Geometry.DenseOpen.WittTransfer
