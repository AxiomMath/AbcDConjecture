/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Curve.Hurwitz.TraceBounds
import AbcDConjecture.ABC.Curve.Hurwitz.Eigenspaces
import AbcDConjecture.ABC.Curve.Hurwitz.Filtration
import AbcDConjecture.ABC.Curve.Hurwitz.FiniteCokernel
import AbcDConjecture.ABC.Curve.Hurwitz.Semisimplicity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Order.Filter.Cofinite

/-!
# Local trace count
-/

namespace AbcDConjecture.ABC.Curve.Hurwitz.Local

open Polynomial Module

public theorem fiber_defect_bound.{u, v} : FiberDefectBound.{u, v} := by
  intro k A _ _ _ _ _ _ _ _ _ _ N h hN
  classical
  have := finite_coker k A
  let m := (LinearMap.charpoly (T k A)).roots
  have hd (a : k) : (fiber A a).ncard + m.count a = N := by
    rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq, gen_eq h]
    exact (single_mode A a).2.trans hN
  have hc : m.card = finrank k (Coker k A) :=
    IsAlgClosed.card_roots_eq_natDegree.trans (LinearMap.charpoly_natDegree _)
  refine ⟨⟨fun a => (single_mode A a).1, fun a => Nat.le.intro (hd a), ?_⟩,
    inferInstance, m.toFinset, ?_⟩
  · exact m.toFinset.eventually_cofinite_notMem.mono fun a ha => by
      simpa [Multiset.count_eq_zero.mpr (show a ∉ m by simpa using ha)] using hd a
  · rw [← hc, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_le_sum fun a _ => Nat.le_sub_of_add_le' (hd a).le

end AbcDConjecture.ABC.Curve.Hurwitz.Local
