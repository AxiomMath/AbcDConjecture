/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Set.Image
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Descent of subspaces closed under entrywise differentiation -/

public section

namespace AbcDConjecture.LogDet

/-- A differentially stable subspace of a coordinate space has generators over the field of
joint constants. -/
theorem span_constant_of_stable {k K H J : Type*} [Field k]
    [Field K] [Algebra k K] [Finite J] (D : H → Derivation k K K)
    (hconst : ∀ z : K, (∀ h, D h z = 0) → z ∈ Set.range (algebraMap k K))
    (U : Submodule K (J → K)) (hU : ∀ h, ∀ v ∈ U, (fun i ↦ D h (v i)) ∈ U) :
    Submodule.span K {v : J → K | v ∈ U ∧ ∀ i, v i ∈ Set.range (algebraMap k K)} = U := by
  classical
  -- Restrict the standard dual basis to `U`; restriction onto its dual is surjective.
  let d := (Pi.basisFun K J).dualBasis
  let r := U.subtype.dualMap
  let p : J → Module.Dual K U := fun i ↦ r (d i)
  have hp (i : J) (x : U) : p i x = (x : J → K) i := by
    simp [p, r, d]
  have hspan : Submodule.span K (Set.range p) = ⊤ := by
    change Submodule.span K (Set.range (r ∘ d)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, d.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr
      (LinearMap.dualMap_surjective_of_injective U.injective_subtype)
  let b := Module.Basis.ofSpan hspan.ge
  let := Module.Finite.finite_basis b
  have hpivot (i : _) : ∃ j : J, p j = b i :=
    Module.Basis.ofSpan_subset hspan.ge ⟨i, rfl⟩
  -- The basis dual to the pivot forms has only zeros and ones at the pivots.
  let e := b.dualBasis.map (Module.evalEquiv K U).symm
  have he (i j : _) : b i (e j) = if i = j then 1 else 0 := by
    simp only [e, Module.Basis.map_apply, Module.apply_evalEquiv_symm_apply,
      Module.Basis.dualBasis_apply_self]
  have hgen (j : _) (i : J) : (e j : J → K) i ∈ Set.range (algebraMap k K) := by
    apply hconst
    intro h
    let w : U := ⟨fun t ↦ D h ((e j : J → K) t), hU h (e j) (e j).property⟩
    have hw : Module.Dual.eval K U w = 0 := by
      apply b.ext
      intro t
      obtain ⟨s, hs⟩ := hpivot t
      change b t w = 0
      rw [← hs, hp]
      change D h ((e j : J → K) s) = 0
      rw [← hp s (e j), hs, he]
      split_ifs <;> simp [Derivation.map_one_eq_zero]
    have hw0 : w = 0 := (Module.evalEquiv K U).injective (by simpa using hw)
    exact congrArg (fun x : U ↦ (x : J → K) i) hw0
  apply le_antisymm (Submodule.span_le.mpr fun v hv ↦ hv.1)
  calc
    U = Submodule.span K (Subtype.val '' Set.range e) :=
      ((U.span_val_image_eq_iff _).mpr e.span_eq).symm
    _ ≤ _ := Submodule.span_mono <| by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨(e j).property, hgen j⟩

end AbcDConjecture.LogDet
