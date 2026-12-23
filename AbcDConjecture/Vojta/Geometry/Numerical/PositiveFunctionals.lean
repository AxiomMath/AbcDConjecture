/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import Mathlib.Basic.NNReal.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Testing pseudoeffectivity by additive functionals

Integer-valued curve degrees allow an additive functional on framed lines that kills the
numerical kernel to descend to the real numerical space. In finite dimension, its nonnegativity
on effective classes then extends to the native pseudoeffective cone in the product topology.
-/

open AlgebraicGeometry Additive
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open scoped NNReal

namespace AbcDConjecture.Vojta.Geometry.Numerical

open Bridge (sheaf)
open Comparison (represents_sheaf numClass_iso)

variable {X : Scheme.{0}}

/-- The native numerical class of a framed line, regarded as a vector in numerical space. -/
@[expose] public noncomputable def lineClass (L : Line X) : numericalSpace X :=
  ⟨numClass (sheaf L), by exact Submodule.subset_span ⟨_, (represents_sheaf L).line, rfl⟩⟩

@[simp] public theorem coe_lineClass (L : Line X) :
    (lineClass L : Curve X → ℝ) = numClass (sheaf L) := rfl

/-- Every class of a line sheaf comes from a framed line. -/
private theorem range_classes :
    Set.range (fun L : Line X => numClass (sheaf L)) = numClass '' {M : X.Modules | IsLine M} := by
  ext y
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨_, (represents_sheaf L).line, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨L, ⟨e⟩⟩ := Comparison.isLine_iff_exists_representation.mp hM
    exact ⟨L, numClass_iso e.symm⟩

/-- An integer-valued family of tests controls all real relations among the test vectors.
Eliminate one nonzero test coordinate using integer multiples, so the new relation still
comes from the group on which the additive functional is defined. -/
private theorem relation
    {G ι σ : Type*} [AddCommGroup G]
    (f : ι → (G →+ ℝ)) (ints : ∀ i g, ∃ z : ℤ, (z : ℝ) = f i g)
    (d : G →+ ℝ) (ker : ∀ g, (∀ i, f i g = 0) → d g = 0)
    (c : σ → ℝ) (s : Finset σ) (x : σ → G)
    (h : ∀ i, ∑ a ∈ s, c a • f i (x a) = 0) :
    ∑ a ∈ s, c a • d (x a) = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert b s hb ih =>
    by_cases hz : ∀ i, f i (x b) = 0
    · rw [Finset.sum_insert hb, ker _ hz, smul_zero, zero_add]
      exact ih x fun i => by simpa [Finset.sum_insert hb, hz] using h i
    obtain ⟨i, hi⟩ := not_forall.mp hz
    choose z he using fun a => ints i (x a)
    let y (a : σ) := z b • x a - z a • x b
    have hy (g : G →+ ℝ) :
        ∑ a ∈ s, c a • g (y a) =
          f i (x b) * ∑ a ∈ insert b s, c a • g (x a) := by
      calc
        _ = ∑ a ∈ insert b s, c a • g (y a) := by
          rw [Finset.sum_insert hb, show y b = 0 from sub_self _, map_zero, smul_zero, zero_add]
        _ = ∑ a ∈ insert b s, (f i (x b) * (c a • g (x a))
            - (c a • f i (x a)) * g (x b)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp only [y, map_sub, map_zsmul, zsmul_eq_mul, he, smul_eq_mul]
          ring1
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero, ← Finset.mul_sum]
    have eq := ih y fun j => by rw [hy, h, mul_zero]
    rw [hy] at eq
    exact (mul_eq_zero.mp eq).resolve_left hi

/-- An additive functional on framed lines that kills the numerical kernel extends to a real
linear form on the native numerical space, when the realized numerical classes are additive. -/
public theorem extends_linear
    (additive : ∀ L M : Line X,
      numClass (sheaf (L * M)) = numClass (sheaf L) + numClass (sheaf M))
    (d : Additive (Line X) →+ ℝ)
    (ker : ∀ L, numClass (sheaf L) = 0 → d (ofMul L) = 0) :
    ∃ F : numericalSpace X →ₗ[ℝ] ℝ, ∀ L, F (lineClass L) = d (ofMul L) := by
  let p := Finsupp.linearCombination ℝ (lineClass (X := X))
  let q := Finsupp.linearCombination ℝ (fun L => d (ofMul L))
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.map_injective_of_injective (numericalSpace X).subtype_injective
    rw [Finsupp.range_linearCombination, Submodule.map_subtype_top,
      Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℝ) range_classes
  let f (t : Curve X) : Additive (Line X) →+ ℝ :=
    AddMonoidHom.mk' (fun L => numClass (sheaf L.toMul) t)
      (fun L M => congrFun (additive L.toMul M.toMul) t)
  have h : LinearMap.ker p ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hx ⊢
    refine relation f (fun _ _ => ⟨_, rfl⟩) d
      (fun _ hg => ker _ (funext hg)) x x.support ofMul ?_
    intro i
    let ev := (LinearMap.proj i).comp (numericalSpace X).subtype
    have eq := congrArg ev hx
    simp only [map_sum, map_smul, map_zero] at eq
    exact eq
  refine ⟨((LinearMap.ker p).liftQ q h).comp
    (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun L => ?_⟩
  rw [show lineClass L = p (Finsupp.single L 1) by simp [p], LinearMap.comp_apply,
    LinearEquiv.coe_coe, p.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  simp [q]

/-- On an integral scheme the native cone generators are precisely the numerical classes of
effective framed lines. -/
public theorem effective_numClasses [IsIntegral X] :
    numClass '' {M : X.Modules | ∃ D, IsEffectiveCartier D ∧ LineOf D M} =
      (fun L : Line X => numClass (sheaf L)) '' {L | Eff L} := by
  ext y
  constructor
  · rintro ⟨M, ⟨D, hD, hM⟩, rfl⟩
    obtain ⟨L, hL⟩ := Comparison.isLine_iff_exists_representation.mp hM.1
    have hEff := hL.eff_iff_cartier.mpr ⟨D, hD, hM⟩
    obtain ⟨e⟩ := hL
    exact ⟨L, hEff, numClass_iso e.symm⟩
  · rintro ⟨L, hL, rfl⟩
    exact ⟨_, ((represents_sheaf L).eff_iff_cartier).mp hL, rfl⟩

/-- A linear form nonnegative on effective framed lines is nonnegative on native
pseudoeffective classes, using the product topology on curve coordinates. -/
public theorem nonneg_of_pseudoeffective [IsIntegral X] [FiniteDimensional ℝ (numericalSpace X)]
    {F : numericalSpace X →ₗ[ℝ] ℝ} (nn : ∀ L, Eff L → 0 ≤ F (lineClass L))
    {z : numericalSpace X} (hz : (z : Curve X → ℝ) ∈ pseudoeff X) : 0 ≤ F z := by
  let v : numericalSpace X → (Curve X → ℝ) := Subtype.val
  let C : Set (numericalSpace X) := {y | 0 ≤ F y}
  have hC : IsClosed C := isClosed_le continuous_const F.continuous_of_finiteDimensional
  have hv : Topology.IsClosedEmbedding v :=
    (numericalSpace X).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  have hclosed := hv.isClosedMap C hC
  unfold pseudoeff at hz
  rw [effective_numClasses] at hz
  suffices hspan : (Submodule.span ℝ≥0
      ((fun L : Line X => numClass (sheaf L)) '' {L | Eff L}) : Set (Curve X → ℝ)) ⊆ v '' C by
    obtain ⟨y, hy, e⟩ := closure_minimal hspan hclosed hz
    exact hv.injective e ▸ hy
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, hL, rfl⟩ := hy
      exact ⟨lineClass L, nn L hL, rfl⟩
    | zero => exact ⟨0, by simp [C], rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨b, hb, rfl⟩ := hz
      refine ⟨a + b, ?_, rfl⟩
      change 0 ≤ F (a + b)
      rw [map_add]
      exact add_nonneg ha hb
    | smul c y _ hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      refine ⟨(c : ℝ) • a, ?_, rfl⟩
      change 0 ≤ F ((c : ℝ) • a)
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg c.prop ha

end AbcDConjecture.Vojta.Geometry.Numerical
