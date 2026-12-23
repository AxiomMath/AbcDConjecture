/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import AbcDConjecture.Vojta.Unbounded.FieldTerms
public import AbcDConjecture.Vojta.Unbounded.Transfer.NegligibleFieldCost
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Jacobian inequalities at high points

These two statements give asymptotic bounds for a finite family of logarithmic Jacobian charts,
uniformly over independent choices of chart at each place. Only the chosen chart is charged: one
logarithmic value-group step at a finite place if any coordinate is not a unit, and zero at
infinity. `dlog` is the canonical logarithmic differential of
`ArithmeticJacobian.BoundedDegreeJacobianBound`.

The height scale absorbs base-field costs through `NegligibleFieldCost`, which permits the rate
to vary with the index. The relative estimate allows evaluations in extensions of uniformly
bounded relative degree and includes a ramification cost. The rational estimate instead uses a
ring homomorphism into the ultraproduct of the base fields and has no ramification cost.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Transcendence.Arith AbcDConjecture.Vojta.Geometry Filter Module

/-- The weighted logarithmic Jacobian sum, after local chart penalties, is eventually at most
`charge (F i) (E i) + ε * H i` for evaluations in extensions of bounded relative degree. -/
def RelativeJacobianBound : Prop :=
  ∀ {ι K : Type} {F E : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra (F i) (E i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, E i} (_heval : ArithmeticJacobian.IsEval u eval)
    (_hdeg : ∃ r, ∀ i, finrank (F i) (E i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, NumberField.absLogHeight₁ (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I]
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (E i) → A,
    (∑ᶠ v : Place (E i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        ArithmeticJacobian.penalty v (fun j => eval (f (sel v) j) i))) ≤
      charge (F i) (E i) + ε * H i

/-- For a purely transcendental function field evaluated in the base fields, the weighted
logarithmic Jacobian sum after local chart penalties is eventually at most `ε * H i`. -/
def RationalJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Countable K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (φ : K →+* Ultrafield u F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, NumberField.absLogHeight₁ ((φ x).rep i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (x : I → K)
    (_ : AlgebraicIndependent ℚ x) (_ : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv ((φ (J (sel v))).rep i)) -
        ArithmeticJacobian.penalty v (fun j => (φ (f (sel v) j)).rep i))) ≤
      ε * H i

end AbcDConjecture.Vojta.Unbounded
