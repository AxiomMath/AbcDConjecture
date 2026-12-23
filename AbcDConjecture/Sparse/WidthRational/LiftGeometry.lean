/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.Newton
public import AbcDConjecture.Sparse.WidthRational.LiftTerms
import AbcDConjecture.Sparse.WidthRational.Lift
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Newton geometry of power-homogenization -/

namespace AbcDConjecture.Sparse

/-- The affine embedding on exponents preserves dimension and extreme points. -/
public theorem powerHomogenize_geometry {n d : ℕ}
    {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin n) R) (hd : 0 < d) :
    newtonDim (powerHomogenize d f) = newtonDim f ∧
    cornerCount (powerHomogenize d f) = cornerCount f := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := fun x ↦ Fin.cons (-(∑ i, x i)) x
      map_add' := fun x y ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Finset.sum_add_distrib, add_comm]
        · simp
      map_smul' := fun c x ↦ by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        · simp }
  let A : (Fin n → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) :=
    ((d : ℝ) • L).toAffineMap +
      AffineMap.const ℝ _ (Fin.cons ((d : ℝ) * f.totalDegree) 0)
  have hA (x : Fin n → ℝ) : A x =
      Fin.cons ((d : ℝ) * ((f.totalDegree : ℝ) - ∑ i, x i)) (fun i ↦ (d : ℝ) * x i) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [A, L, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, mul_add, add_comm]
    · simp [A, L, Pi.smul_apply, smul_eq_mul]
  have hAinj : Function.Injective A := by
    intro x y hxy
    rw [hA, hA] at hxy
    funext i
    have hi := congrFun hxy i.succ
    simp only [Fin.cons_succ] at hi
    exact mul_left_cancel₀ (Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne' hi
  have hpoint (e : Fin n →₀ ℕ) (he : e ∈ f.support) :
      exponentPoint ℝ (liftExponent f.totalDegree d e) = A (exponentPoint ℝ e) := by
    have hsum : ∑ i, e i ≤ f.totalDegree := by
      rw [← Finsupp.sum_fintype e (fun _ k ↦ k) (fun _ ↦ rfl)]
      exact MvPolynomial.le_totalDegree he
    rw [hA]
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [exponentPoint, liftExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
        Fin.cons_zero, Nat.cast_mul, Nat.cast_sub hsum, Nat.cast_sum]
    · simp only [exponentPoint, liftExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
        Fin.cons_succ, Nat.cast_mul]
  have hHull : newtonPolytope (powerHomogenize d f) = A '' newtonPolytope f := by
    unfold newtonPolytope
    rw [A.image_convexHull, (powerHomogenize_terms f hd).2.1, Finset.coe_image,
      Set.image_image, Set.image_image]
    exact congrArg (convexHull ℝ) (Set.image_congr hpoint)
  constructor
  · unfold newtonDim
    rw [hHull, ← A.map_vectorSpan]
    exact (Submodule.equivMapOfInjective A.linear (A.linear_injective_iff.mpr hAinj)
      (vectorSpan ℝ (newtonPolytope f))).finrank_eq.symm
  · have hSegment (x a b : Fin n → ℝ) :
        A x ∈ openSegment ℝ (A a) (A b) ↔ x ∈ openSegment ℝ a b := by
      rw [← image_openSegment ℝ A a b, hAinj.mem_set_image]
    have hExtreme (s : Set (Fin n → ℝ)) :
        A '' s.extremePoints ℝ = (A '' s).extremePoints ℝ := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_extremePoints_iff_left] at hx ⊢
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact congrArg A (hx.2 a ha b hb ((hSegment x a b).mp hab))
      · intro hz
        rw [mem_extremePoints_iff_left] at hz
        obtain ⟨x, hx, rfl⟩ := hz.1
        refine ⟨x, mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩, rfl⟩
        intro a ha b hb hab
        exact hAinj (hz.2 (A a) ⟨a, ha, rfl⟩ (A b) ⟨b, hb, rfl⟩ ((hSegment x a b).mpr hab))
    unfold cornerCount
    rw [hHull, ← hExtreme]
    exact Set.ncard_image_of_injective _ hAinj

end AbcDConjecture.Sparse
