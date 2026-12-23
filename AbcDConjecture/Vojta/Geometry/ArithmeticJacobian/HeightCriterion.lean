/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic

/-!
# Arithmetic Jacobian estimate in bounded degree

`BoundedDegreeJacobianBound` is an asymptotic bound on the logarithmic Jacobians of a function
field evaluated in number fields of bounded degree.

* Each `J` is a logarithmic Jacobian relative to a common determinant. The weighted logarithmic sum
  allows a different choice from the finite chart list at each place.
* A finite place incurs one step `log p / e` if any coordinate in its chosen chart is not a unit.
  Multiplying by the local weight gives the log norm divided by the field degree.
* `IsEval` describes specialization by representatives of a homomorphism into the ultraproduct.
  Each fixed finite list of nonzero functions is eventually nonzero under specialization.
* The scale `H` tends to infinity. Number fields may vary with bounded degree; the discriminant
  term is normalized as in `logDiscr`.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

open Module Filter AbcDConjecture.Transcendence.Arith

structure IsEval {ι K : Type} {F : ι → Type} [Field K] [∀ i, Field (F i)]
    (u : Ultrafilter ι) (eval : K → ∀ i, F i) : Prop where
  zero : ∀ᶠ i in u, eval 0 i = 0
  one : ∀ᶠ i in u, eval 1 i = 1
  add (x y : K) : ∀ᶠ i in u, eval (x + y) i = eval x i + eval y i
  mul (x y : K) : ∀ᶠ i in u, eval (x * y) i = eval x i * eval y i

def BoundedDegreeJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {eval : K → ∀ i, F i} (_heval : IsEval u eval)
    (_hdeg : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (_hlim : Tendsto H u atTop)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, NumberField.absLogHeight₁ (eval x i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K Ω[K⁄ℚ])
    {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv (eval (J (sel v)) i)) -
        penalty v (fun j => eval (f (sel v) j) i))) ≤
      Real.log |NumberField.discr (F i)| / Module.finrank ℚ (F i) + ε * H i

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
