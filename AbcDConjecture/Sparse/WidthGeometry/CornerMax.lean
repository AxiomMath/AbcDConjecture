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
import AbcDConjecture.Sparse.WidthGeometry.CornersLeTerms
import AbcDConjecture.Sparse.WidthGeometry.WeightLinear
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Set.Finite.Lemmas

/-! # Corners attaining extrema of weights -/

namespace AbcDConjecture.Sparse

/-- For a nonempty finite support, every integer weight attains its maximum at one of
the `cornerCount f` supported extreme points of the Newton polytope. -/
public theorem exists_corner_max {n : ℕ} {R : Type*}
    [CommSemiring R] (f : MvPolynomial (Fin n) R) (h : f.support.Nonempty) :
    ∃ J : Finset (Fin n →₀ ℕ),
      (∀ e, e ∈ J ↔ e ∈ f.support ∧ exponentPoint ℝ e ∈ (newtonPolytope f).extremePoints ℝ) ∧
      J.card = cornerCount f ∧ ∀ w : Fin n → ℤ, ∃ e ∈ J, ∀ a ∈ f.support,
        Finsupp.weight w a ≤ Finsupp.weight w e := by
  classical
  let C := (newtonPolytope f).extremePoints ℝ
  let J := f.support.filter fun e ↦ exponentPoint ℝ e ∈ C
  have hJ (e : Fin n →₀ ℕ) : e ∈ J ↔ e ∈ f.support ∧ exponentPoint ℝ e ∈ C :=
    Finset.mem_filter
  have hsubset : C ⊆ exponentPoint ℝ '' (f.support : Set (Fin n →₀ ℕ)) :=
    (corners_le_terms f).1
  have himage : exponentPoint ℝ '' (J : Set (Fin n →₀ ℕ)) = C := by
    apply Set.Subset.antisymm
    · rintro _ ⟨e, he, rfl⟩
      exact ((hJ e).mp he).2
    · intro x hx
      obtain ⟨e, he, rfl⟩ := hsubset hx
      exact ⟨e, (hJ e).mpr ⟨he, hx⟩, rfl⟩
  refine ⟨J, hJ, ?_, ?_⟩
  · have hinj : Function.Injective (exponentPoint ℝ : (Fin n →₀ ℕ) → Fin n → ℝ) := by
      intro a b hab
      ext i
      exact Nat.cast_injective (congrFun hab i)
    calc
      J.card = (J : Set (Fin n →₀ ℕ)).ncard := (Set.ncard_coe_finset J).symm
      _ = (exponentPoint ℝ '' (J : Set (Fin n →₀ ℕ))).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
      _ = cornerCount f := congrArg Set.ncard himage
  · have hfinite := f.support.finite_toSet.image (exponentPoint ℝ)
    have hCfinite : C.Finite := hfinite.subset hsubset
    have hP : IsCompact (newtonPolytope f) := hfinite.isCompact_convexHull ℝ
    have hhull : convexHull ℝ C = newtonPolytope f := by
      have hclosure : closure (convexHull ℝ C) = newtonPolytope f :=
        closure_convexHull_extremePoints hP (convex_convexHull _ _)
      rwa [(hCfinite.isClosed_convexHull ℝ).closure_eq] at hclosure
    have hmem (a : Fin n →₀ ℕ) (ha : a ∈ f.support) :
        exponentPoint ℝ a ∈ newtonPolytope f := subset_convexHull ℝ _ ⟨a, ha, rfl⟩
    have hC : C.Nonempty := by
      apply (convexHull_nonempty_iff (𝕜 := ℝ)).mp
      rw [hhull]
      obtain ⟨a, ha⟩ := h
      exact ⟨_, hmem a ha⟩
    intro w
    let L := weightLinear w
    obtain ⟨y, hy, hymax⟩ := Set.exists_max_image C L hCfinite hC
    have hhalf : convexHull ℝ C ⊆ {x | L x ≤ L y} :=
      convexHull_min (fun x hx ↦ hymax x hx) (convex_halfSpace_le L.isLinear (L y))
    rw [hhull] at hhalf
    rw [← himage] at hy
    obtain ⟨e, he, rfl⟩ := hy
    refine ⟨e, he, fun a ha ↦ (Int.cast_le (R := ℝ)).mp ?_⟩
    simpa [L, weightLinear_exponentPoint] using hhalf (hmem a ha)

end AbcDConjecture.Sparse
