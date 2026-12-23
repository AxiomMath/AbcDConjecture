/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.WidthRational.Lift
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Weight

/-! # Terms of the power-homogenized polynomial -/

namespace AbcDConjecture.Sparse

/-- Positive power-homogenization preserves coefficients on an injectively lifted support. -/
public theorem powerHomogenize_terms {n d : ℕ} {R : Type*}
    [CommSemiring R] (f : MvPolynomial (Fin n) R) (hd : 0 < d) :
    (∀ D, Function.Injective (liftExponent (n := n) D d)) ∧
    (powerHomogenize d f).support = f.support.image (liftExponent f.totalDegree d) ∧
    (∀ e, (powerHomogenize d f).coeff (liftExponent f.totalDegree d e) = f.coeff e) ∧
    (powerHomogenize d f).IsHomogeneous (d * f.totalDegree) := by
  have hinj (D : ℕ) : Function.Injective (liftExponent (n := n) D d) := by
    intro a b hab
    apply Finsupp.ext
    intro i
    apply Nat.eq_of_mul_eq_mul_left hd
    simpa only [liftExponent, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_succ] using
      congrArg (fun e : Fin (n + 1) →₀ ℕ ↦ e i.succ) hab
  have hsupport : (powerHomogenize d f).support =
      f.support.image (liftExponent f.totalDegree d) :=
    Finsupp.mapDomain_support_of_injective (hinj _) (AddMonoidAlgebra.coeff f)
  refine ⟨hinj, hsupport, fun e ↦ ?_, ?_⟩
  · exact Finsupp.mapDomain_apply_of_injective (hinj _) (AddMonoidAlgebra.coeff f) e
  · intro a ha
    have ha' := MvPolynomial.mem_support_iff.mpr ha
    rw [hsupport] at ha'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha'
    have hdeg := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype e (fun _ a ↦ a) (fun _ ↦ rfl)] at hdeg
    change Finsupp.weight (fun _ ↦ (1 : ℕ)) (liftExponent f.totalDegree d e) = d * f.totalDegree
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [liftExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
      Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, ← Nat.mul_add, Nat.sub_add_cancel hdeg]

end AbcDConjecture.Sparse
