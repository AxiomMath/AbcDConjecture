/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
public import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Basic
public import AbcDConjecture.Vojta.Geometry.Slope.TangentTensorCriterion
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalCost
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Arithmetic Jacobian estimate in bounded degree

For sequences of bounded degree, the asymptotic logarithmic Jacobian excess over the truncated and
ramification charges is at most zero.
-/

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian

open Filter MeasureTheory Module AbcDConjecture.Transcendence.Arith

section Dimension

variable (L E : Type) [Field L] [Field E] [CharZero L] [CharZero E]
    [Algebra L E] [FiniteDimensional L E] [Algebra.EssFiniteType ℚ E]
open IntermediateField

private lemma countable : Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

include E in
private lemma finite_der : FiniteDimensional L (Derivation ℚ L L) := by
  have : FiniteDimensional L (Dual E Ω[E⁄ℚ]) := Module.Finite.trans E _
  refine FiniteDimensional.of_injective (extend (L := L) E) ?_
  intro d d' h
  apply DFunLike.ext
  intro x
  apply (algebraMap L E).injective
  rw [← extend_D, ← extend_D, h]

end Dimension

private lemma no_bad {ι : Type} {A : ι → Type} [∀ i, Nonempty (A i)] {u : Ultrafilter ι}
    {f : ∀ i, A i → ℝ} {B : ι → ℝ}
    (h : ∀ a : ∀ i, A i, ¬ ∀ᶠ i in u, B i < f i (a i)) :
    ∀ᶠ i in u, ∀ x, f i x ≤ B i := by
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  exact h (fun i => Classical.epsilon fun x => B i < f i x)
    (bad.mono fun _ => Classical.epsilon_spec)

public theorem boundedDegreeJacobianBound (hiso : DlogIsometry) (hlim : ArithmeticLimitTheorem)
    (htensor : TensorBound) : BoundedDegreeJacobianBound := by
  intro ι K F _ _ _ _ _ u eval heval hdeg H hH hsmall I _ _ b A _ _ f hf J hJ hn ε hε
  apply no_bad
  intro sel bad
  obtain ⟨W⟩ := exists_witness heval hdeg hH hsmall (fun p : A × I => f p.1 p.2)
  have := countable W.E
  have : Countable W.L := (algebraMap W.L W.E).injective.countable
  have := finite_der W.L W.E
  obtain ⟨ℓ, hj⟩ := hlim u H W.N W.φ hH W.small
  obtain ⟨steps, jac⟩ := hj (algebraMap W.L W.E) W.rat
  let G := ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)
  have triv v q : G.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change ℓ.G.abs v (algebraMap W.L W.E _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.trivial_rat ℓ v q
  obtain ⟨m, hm, localBound⟩ := exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  choose C hint hneg hpays using fun g => W.negative ℓ f J sel g hf hH hε bad
  have neg : (∫ v, ∑ g, C g v ∂ℓ.G.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => hneg g) Finset.univ_nonempty
  refine neg.not_ge (htensor W.L ℓ.V ℚ G ℓ.τ (.of_forall triv) steps jac _ m hm _
    (integrable_finsetSum _ (fun g _ => hint g)) (.of_forall fun v => ?_))
  refine localBound (ℓ.G.abs v) (ℓ.G.nonarch v) (W.ball ℓ v) (fun g => C g v) (fun g => ?_)
  obtain ⟨a, hp⟩ := hpays g v
  refine ⟨a, fun d hd => ?_⟩
  refine (W.spot_bound ℓ v g hiso (fun p => hf p.1 p.2) (fun i => (a, i)) hp d hd).trans_eq ?_
  rw [Real.exp_add, Real.exp_log ((ℓ.G.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian
