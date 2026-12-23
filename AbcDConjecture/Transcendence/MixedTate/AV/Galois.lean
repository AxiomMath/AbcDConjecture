/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Fields.Automorphism
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Joint detection of zero by field automorphisms

Over a characteristic-zero field `k`, the automorphisms of an algebraically closed
extension `K` detect zero coefficients on `k`-linearly independent vectors. This
implies that the corresponding evaluations on `K ⊗[k] A` jointly detect zero.
-/

@[expose] public section
noncomputable section

open scoped BigOperators TensorProduct

universe u

namespace AbcDConjecture.Transcendence.Fields

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed K]

/-- If every conjugate coefficient family gives a zero linear combination, then the
coefficients on its finite index set vanish. -/
lemma coeff_zero_of_galois {V : Type*} [AddCommGroup V] [Module k V] [Module K V]
    [IsScalarTower k K V] {ι : Type*} {a : ι → V} (ha : LinearIndependent k a)
    (s : Finset ι) (t : ι → K)
    (h : ∀ σ : K ≃ₐ[k] K, ∑ i ∈ s, σ (t i) • a i = 0) :
    ∀ i ∈ s, t i = 0 := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi] at h
    by_cases ht : t i = 0
    · simp only [ht, map_zero, zero_smul, zero_add] at h
      simpa [ht] using ih t h
    exfalso
    let u j := (t i)⁻¹ * t j
    have hu (σ : K ≃ₐ[k] K) : ∑ j ∈ s, σ (u j) • a j = -a i := by
      apply eq_neg_of_add_eq_zero_right
      simpa [smul_add, Finset.smul_sum, smul_smul, u, ht] using
        congrArg (fun v => σ ((t i)⁻¹) • v) (h σ)
    have fixed (j : ι) (hj : j ∈ s) : ∃ r, algebraMap k K r = u j := by
      apply (fixed_iff k _).mp
      intro τ
      apply sub_eq_zero.mp
      exact ih (fun j => τ (u j) - u j) (fun σ => by
        simp_rw [map_sub, sub_smul, Finset.sum_sub_distrib, hu]
        exact sub_eq_zero.mpr (hu (τ.trans σ))) j hj
    have mem : -a i ∈ Submodule.span k (a '' ↑s) := by
      rw [← hu 1]
      refine Submodule.sum_mem _ fun j hj => ?_
      obtain ⟨r, e⟩ := fixed j hj
      rw [AlgEquiv.one_apply, ← e, algebraMap_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    exact ha.notMem_span_image (s := ↑s) hi ((Submodule.neg_mem_iff _).mp mem)

open Algebra.TensorProduct

/-- The evaluations on `K ⊗[k] A` induced by `j ∘ σ` and the identity on `A`
have trivial common kernel as `σ` ranges over the `k`-automorphisms of `K`. -/
lemma tensor_zero_of_galois {A : Type u} [CommRing A] [Algebra k A]
    (j : K →ₐ[k] A) (x : K ⊗[k] A)
    (h : ∀ σ : K ≃ₐ[k] K, lift (j.comp σ.toAlgHom) (AlgHom.id k A)
      (fun _ _ => Commute.all ..) x = 0) :
    x = 0 := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k K A := .of_algebraMap_eq (fun r => (j.commutes r).symm)
  let b := Module.Free.chooseBasis k A
  let t := (b.baseChange K).repr x
  have e : ∑ i ∈ t.support, t i ⊗ₜ[k] b i = x := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum,
      Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      using (b.baseChange K).linearCombination_repr x
  rw [← e] at h ⊢
  have hc (σ : K ≃ₐ[k] K) : ∑ i ∈ t.support, σ (t i) • b i = 0 := by
    specialize h σ
    simp only [map_sum, lift_tmul] at h
    simp only [Algebra.smul_def]
    exact h
  exact Finset.sum_eq_zero fun i hi => by
    rw [coeff_zero_of_galois b.linearIndependent _ _ hc i hi, TensorProduct.zero_tmul]

end AbcDConjecture.Transcendence.Fields
