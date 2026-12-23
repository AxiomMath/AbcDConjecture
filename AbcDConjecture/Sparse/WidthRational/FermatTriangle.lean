/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Sparse.WidthRational.Polynomials
public import AbcDConjecture.Sparse.WidthGeometry.PolyPositive
import AbcDConjecture.Sparse.Newton
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Newton triangle of the Fermat line -/

namespace AbcDConjecture.Sparse

private theorem fermat_single_ne (i : Fin 2) : Finsupp.single i (1 : ℕ) ≠ 0 := by
  simp

private theorem fermat_singles_ne : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single 1 1 :=
  fun h ↦ (show (0 : Fin 2) ≠ 1 by decide) (Finsupp.single_left_injective one_ne_zero h)

/-- The support of `X₀ + X₁ - 1` consists of the origin and the two unit exponents. -/
public theorem fermatLine_support :
    fermatLine.support = {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
  ext m
  rw [MvPolynomial.mem_support_iff, fermatLine, MvPolynomial.coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
    MvPolynomial.coeff_one]
  rcases eq_or_ne m 0 with rfl | h₀
  · simp
  rcases eq_or_ne m (Finsupp.single 0 1) with rfl | hx
  · simp [Ne.symm fermat_singles_ne, Ne.symm (fermat_single_ne 0)]
  rcases eq_or_ne m (Finsupp.single 1 1) with rfl | hy
  · simp [fermat_singles_ne, Ne.symm (fermat_single_ne 1)]
  · simp [h₀, h₀.symm, hx, hx.symm, hy, hy.symm]

private def triangleVertices : Set (Fin 2 → ℝ) := {0, Pi.single 0 1, Pi.single 1 1}

private theorem fermatLine_exponentImage :
    exponentPoint ℝ '' (fermatLine.support : Set (Fin 2 →₀ ℕ)) = triangleVertices := by
  have hsingle (i : Fin 2) : exponentPoint ℝ (Finsupp.single i 1) = Pi.single i 1 := by
    ext j
    by_cases h : j = i <;> simp [exponentPoint, h]
  simp [fermatLine_support, triangleVertices, hsingle,
    show exponentPoint ℝ (0 : Fin 2 →₀ ℕ) = 0 by ext; simp [exponentPoint]]

private theorem fermatLine_dim : newtonDim fermatLine = 2 := by
  unfold newtonDim newtonPolytope
  rw [fermatLine_exponentImage]
  have hv : vectorSpan ℝ (convexHull ℝ triangleVertices) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin 2)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    have hi : (Pi.single i (1 : ℝ) : Fin 2 → ℝ) ∈ triangleVertices := by
      by_cases h : i = 0
      · simp [triangleVertices, h]
      · simp [triangleVertices, Fin.eq_one_of_ne_zero i h]
    have h₀ : (0 : Fin 2 → ℝ) ∈ triangleVertices := by simp [triangleVertices]
    simpa using vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ hi) (subset_convexHull ℝ _ h₀)
  rw [hv, finrank_top, Module.finrank_fin_fun]

private theorem triangle_bounds {x : Fin 2 → ℝ} (hx : x ∈ convexHull ℝ triangleVertices) :
    (∀ i, 0 ≤ x i) ∧ x 0 + x 1 ≤ 1 := by
  let T : Set (Fin 2 → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ p 0 + p 1 ≤ 1}
  have hT : Convex ℝ T := by
    intro p hp q hq a b ha hb hab
    change (∀ i, 0 ≤ p i) ∧ p 0 + p 1 ≤ 1 at hp
    change (∀ i, 0 ≤ q i) ∧ q 0 + q 1 ≤ 1 at hq
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
    change a * p 0 + b * q 0 + (a * p 1 + b * q 1) ≤ 1
    have hpa := mul_le_mul_of_nonneg_left hp.2 ha
    have hqb := mul_le_mul_of_nonneg_left hq.2 hb
    linarith only [hpa, hqb, hab]
  have hsubset : triangleVertices ⊆ T := by
    intro p hp
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 := h01.symm
    simp only [triangleVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · simp [T]
    · simp [T, h10]
    · simp [T, h01]
  exact convexHull_min hsubset hT hx

private theorem triangle_extremePoints :
    (convexHull ℝ triangleVertices).extremePoints ℝ = triangleVertices := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro v hv
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ hv, ?_⟩
  rintro x hx y hy ⟨a, b, ha, hb, hab, h⟩
  have hx' := triangle_bounds hx
  have hy' := triangle_bounds hy
  have he (i : Fin 2) : a * x i + b * y i = v i := congrFun h i
  -- A tight inequality at a point inside a segment is tight at its endpoints.
  have hzero (i : Fin 2) (hi : v i = 0) : x i = 0 := by
    by_contra! hn
    have hp := mul_pos ha (lt_of_le_of_ne (hx'.1 i) (Ne.symm hn))
    have hq := mul_nonneg hb.le (hy'.1 i)
    linarith only [hp, hq, he i, hi]
  have hone (hi : v 0 + v 1 = 1) : x 0 + x 1 = 1 := by
    by_contra! hn
    have hp := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx'.2 hn) ha
    have hq := mul_le_mul_of_nonneg_left hy'.2 hb.le
    linarith only [hp, hq, he 0, he 1, hi, hab]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 := h01.symm
  simp only [triangleVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl
  · exact funext fun i ↦ hzero i rfl
  · have hx1 := hzero 1 (by simp [h10])
    have hs := hone (by simp [h10])
    have hx0 : x 0 = 1 := by linarith only [hx1, hs]
    funext i
    by_cases hi : i = 0
    · simpa [hi] using hx0
    · simpa [Fin.eq_one_of_ne_zero i hi, h10] using hx1
  · have hx0 := hzero 0 (by simp [h01])
    have hs := hone (by simp [h01])
    have hx1 : x 1 = 1 := by linarith only [hx0, hs]
    funext i
    by_cases hi : i = 0
    · simpa [hi, h01] using hx0
    · simpa [Fin.eq_one_of_ne_zero i hi] using hx1

/-- The Fermat line has the standard unit triangle as its Newton polytope. -/
public theorem fermatLine_invariants :
    fermatLine.support.card = 3 ∧ newtonDim fermatLine = 2 ∧ cornerCount fermatLine = 3 ∧
      polyWidth fermatLine = 1 := by
  have hcard : fermatLine.support.card = 3 := by
    rw [fermatLine_support, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simpa using fermat_singles_ne
    · simp [Ne.symm (fermat_single_ne 0), Ne.symm (fermat_single_ne 1)]
  refine ⟨hcard, fermatLine_dim, ?_, ?_⟩
  · rw [cornerCount, newtonPolytope, fermatLine_exponentImage, triangle_extremePoints,
      ← fermatLine_exponentImage, Set.ncard_image_of_injective, Set.ncard_coe_finset, hcard]
    intro e e' h
    ext i
    exact Nat.cast_inj.mp (congrFun h i : (e i : ℝ) = (e' i : ℝ))
  · have hpos := polyWidth_pos fermatLine (by decide) fermatLine_dim
    apply le_antisymm _ hpos
    let w : Fin 2 → ℤ := Pi.single 0 1
    have hw : w ≠ 0 := by
      intro h
      have := congrFun h 0
      simp [w] at this
    have hspread : weightSpread fermatLine.support (Finsupp.weight w) = 1 := by
      rw [weightSpread, fermatLine_support]
      norm_num [Finset.sup_insert, Finset.sup_singleton, Finsupp.weight_single, w, Pi.single_apply,
        show (1 : Fin 2) ≠ 0 by decide]
    exact Nat.sInf_le ⟨w, hw, hspread⟩

end AbcDConjecture.Sparse
