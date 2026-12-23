/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Transfer.JacobianInequalities
import AbcDConjecture.Vojta.Unbounded.Transfer.ConjugateSequences
import AbcDConjecture.Vojta.Unbounded.Transfer.GlobalRamification
import AbcDConjecture.Vojta.Unbounded.Transfer.LimitingCount
import AbcDConjecture.Vojta.Unbounded.Transfer.LocalRamification
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.ConjugateTensor
import AbcDConjecture.Vojta.Geometry.ArithmeticLimit.Construction
import AbcDConjecture.Vojta.Geometry.Slope.TangentTensorBound
import AbcDConjecture.Vojta.Geometry.InvariantTheory.TensorCertificate
import AbcDConjecture.Vojta.Geometry.LogDifferential.Isometry
import all AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.BoundedDegree

/-!
# Arithmetic Jacobian estimate in bounded relative degree

The asymptotic relative logarithmic Jacobian excess is nonpositive under the stated truncated and
ramification charges.
-/

namespace AbcDConjecture.Vojta.Unbounded

open AbcDConjecture.Vojta.Geometry Transfer
open Filter MeasureTheory Module AbcDConjecture.Transcendence.Arith

/-- Transfer the rational Jacobian inequality to bounded relative extensions, charging the
relative ramification at the finite places. -/
public theorem relativeJacobianBound_of_rationalJacobian (r : RationalJacobianBound) :
    RelativeJacobianBound := by
  have htensor : TensorBound := tensorBound InvariantTheory.tensorPrinciple dlogIsometry
  intro ι K B F _ _ _ _ _ _ _ _ u eval heval hdeg H hH hc hsmall I _ _ b A _ _ f hf J hJ hn ε hε
  apply ArithmeticJacobian.no_bad
  intro sel bad
  obtain ⟨W⟩ := exists_witness heval hdeg hH hc hsmall (fun p : A × I => f p.1 p.2)
  have := ArithmeticJacobian.countable W.E
  have : Countable W.L := (algebraMap W.L W.E).injective.countable
  have := ArithmeticJacobian.finite_der W.L W.E
  obtain ⟨ℓ⟩ := ArithmeticLimit.construct H W.φ hH W.small
  have steps := W.baseSeq.steps ℓ
  have jac := W.baseSeq.logJac ℓ r hH hc W.small
  let G := ArithmeticLimit.restrict ℓ.G (algebraMap W.L W.E)
  have triv v q : G.abs v (algebraMap ℚ W.L q) ≤ 1 := by
    change ℓ.G.abs v (algebraMap W.L W.E _) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    exact W.trivial_rat ℓ v q
  obtain ⟨m, hm, localBound⟩ := ArithmeticJacobian.exists_tensor W.fixed W.θ W.smul_θ b f J hJ hn
  choose C hint hneg hpays using fun g => W.negative ℓ f J sel g hf hH hε bad
  have neg : (∫ v, ∑ g, C g v ∂ℓ.G.μ) < 0 := by
    rw [integral_finsetSum _ (fun g _ => hint g)]
    exact Finset.sum_neg (fun g _ => hneg g) Finset.univ_nonempty
  refine neg.not_ge (htensor W.L ℓ.V ℚ G _ (.of_forall triv) steps jac _ m hm _
    (integrable_finsetSum _ (fun g _ => hint g)) (.of_forall fun v => ?_))
  refine localBound (ℓ.G.abs v) (ℓ.G.nonarch v) (W.ball ℓ v) (fun g => C g v) (fun g => ?_)
  obtain ⟨a, hp⟩ := hpays g v
  refine ⟨a, fun d hd => ?_⟩
  refine (W.spot_bound ℓ v g dlogIsometry (fun p => hf p.1 p.2)
    (fun i => (a, i)) hp d hd).trans_eq ?_
  rw [Real.exp_add, Real.exp_log ((ℓ.G.abs v).pos ((map_ne_zero _).mpr (hn a)))]

end AbcDConjecture.Vojta.Unbounded
