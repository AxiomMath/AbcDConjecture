/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.SlotDefs
public import AbcDConjecture.ABC.Witt.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Weight

/-!
# Normal-form coordinates for packets

The variables indexed by `Slot`, including `centerVar`, are the coordinates before translation.
Each unitriangular group element gives a translated generic point satisfying triangularity and
degree bounds. Undoing a mask recovers the central coordinates. An elementary path anchored at a
prescribed integer admits changes of increment that preserve through-weight jet equalities.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC.Decoder

open MvPolynomial AbcDConjecture.ABC.Witt

/-- Central vector of the generic point. -/
def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)

/-- Family of polynomial shifts to be realized by unitriangular action. -/
structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  /-- Point obtained by translating generic normal coordinates. -/
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  /-- Translation unitriangular wrt Carnot weight. -/
  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      AddMonoidAlgebra.coeff (aeval (point g) (monomial n (1 : ZMod p))) m =
        if n = m then 1 else 0
  /-- Reading the center after undoing a mask. -/
  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  /-- Path anchored at parameter `t`, controlled locally about each parameter `x`. -/
  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)

def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)

end AbcDConjecture.ABC.Decoder
