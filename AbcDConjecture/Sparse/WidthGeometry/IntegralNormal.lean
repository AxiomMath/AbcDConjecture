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
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-! # Integral normals of deficient Newton polytopes -/

namespace AbcDConjecture.Sparse

/-- A deficient exponent support has a nonzero integral normal, not just a real normal. -/
public theorem exists_integral_normal {n : ℕ} {R : Type*}
    [CommSemiring R] (f : MvPolynomial (Fin n) R) (h : newtonDim f < n) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧ ∃ c : ℤ, ∀ e ∈ f.support, Finsupp.weight w e = c := by
  classical
  let D : Set (Fin n → ℚ) := {v | ∃ e ∈ f.support, ∃ e' ∈ f.support,
    v = exponentPoint ℚ e - exponentPoint ℚ e'}
  let V := Submodule.span ℚ D
  let W := vectorSpan ℝ (newtonPolytope f)
  have hpoint {e : Fin n →₀ ℕ} (he : e ∈ f.support) :
      exponentPoint ℝ e ∈ newtonPolytope f :=
    subset_convexHull ℝ _ ⟨e, he, rfl⟩
  -- A rational combination of exponent differences casts into the real direction space.
  have hcast {x : Fin n → ℚ} (hx : x ∈ V) : (fun i ↦ (x i : ℝ)) ∈ W := by
    refine Submodule.span_induction (p := fun x _ ↦ (fun i ↦ (x i : ℝ)) ∈ W)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨e, he, e', he', rfl⟩
      convert vsub_mem_vectorSpan ℝ (hpoint he) (hpoint he') using 1
      funext i
      simp [exponentPoint]
    · convert W.zero_mem using 1
      funext i
      simp
    · intro x y _ _ hx hy
      convert W.add_mem hx hy using 1
      funext i
      simp
    · intro a x _ hx
      convert W.smul_mem (a : ℝ) hx using 1
      funext i
      simp [smul_eq_mul]
  have hV : V < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hW : W = ⊤ := by
      refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun ℝ (Fin n))).2 fun i ↦ ?_
      have hi : Pi.basisFun ℚ (Fin n) i ∈ V := by simp [htop]
      have hunit : (fun j ↦ ((Pi.basisFun ℚ (Fin n) i j : ℚ) : ℝ)) =
          Pi.basisFun ℝ (Fin n) i := by
        funext j
        by_cases hij : j = i <;> simp [Pi.basisFun_apply, hij]
      exact hunit ▸ hcast hi
    change Module.finrank ℝ W < n at h
    rw [hW, finrank_top, Module.finrank_fin_fun] at h
    exact (lt_irrefl n) h
  obtain ⟨L, hL, hker⟩ := V.exists_le_ker_of_lt_top hV
  let a : Fin n → ℚ := fun i ↦ L (Pi.basisFun ℚ (Fin n) i)
  have hLsum (x : Fin n → ℚ) : L x = ∑ i, x i * a i := by
    have hs : ∑ i, x i • Pi.basisFun ℚ (Fin n) i = x := by
      simpa using (Pi.basisFun ℚ (Fin n)).sum_equivFun x
    calc
      L x = L (∑ i, x i • Pi.basisFun ℚ (Fin n) i) := congrArg L hs.symm
      _ = _ := by simp [a, smul_eq_mul]
  -- Clear denominators using the product of all coordinate denominators.
  let den : Fin n → ℚ := fun i ↦ (a i).den
  let q : ℚ := ∏ i, den i
  let w : Fin n → ℤ := fun i ↦ (∏ j ∈ Finset.univ.erase i, ((a j).den : ℤ)) * (a i).num
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [den]
  have hw (i : Fin n) : (w i : ℚ) = q * a i := by
    have hprod := Finset.prod_erase_mul Finset.univ den (Finset.mem_univ i)
    change _ = q at hprod
    rw [← hprod, mul_assoc]
    simp [w, den, Rat.den_mul_eq_num]
  have hwn : w ≠ 0 := by
    intro hwz
    apply hL
    have ha (i : Fin n) : a i = 0 := by
      have hqa : q * a i = 0 := by simpa [hwz] using (hw i).symm
      exact (mul_eq_zero.mp hqa).resolve_left hq
    ext x
    simp [hLsum, ha]
  have hweight (e : Fin n →₀ ℕ) : (Finsupp.weight w e : ℚ) = q * L (exponentPoint ℚ e) := by
    rw [Finsupp.weight_eq_sum, Int.cast_sum, hLsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hw]
    exact mul_left_comm _ _ _
  refine ⟨w, hwn, ?_⟩
  by_cases hE : f.support.Nonempty
  · obtain ⟨e', he'⟩ := hE
    refine ⟨Finsupp.weight w e', fun e he ↦ ?_⟩
    have hz : L (exponentPoint ℚ e - exponentPoint ℚ e') = 0 :=
      hker (Submodule.subset_span ⟨e, he, e', he', rfl⟩)
    rw [map_sub, sub_eq_zero] at hz
    exact Int.cast_injective (α := ℚ) (by rw [hweight, hweight, hz])
  · exact ⟨0, fun e he ↦ (hE ⟨e, he⟩).elim⟩

end AbcDConjecture.Sparse
