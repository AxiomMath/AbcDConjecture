/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.ForcedRational
public import AbcDConjecture.Identities.PrimitiveDegree
public import AbcDConjecture.Identities.PlaneFactor
import AbcDConjecture.Identities.IdentityExtension

/-! # Exceptional image of a primitive identity, following Lemma 5.1 -/

public section

namespace AbcDConjecture.Identities

open AbcDConjecture.Transcendence (qbar)
open UniqueFactorizationMonoid

/-- The exceptional-curve consequence following Lemma 5.1: above the strict slope the geometric
image has the full parameter degree and lies on the given exceptional equation. In the four-term
plane it is an irreducible component. -/
theorem primitive_component (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1)
    (P : MvPolynomial (Fin n) ℚ) (hP : P ≠ 0) (hhom : P.IsHomogeneous P.totalDegree)
    (hbound : ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
      MvPolynomial.eval (fun i ↦ (x i.succ : ℚ)) P ≠ 0 →
      (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (1 + ε))
    (f : Fin (n + 1) → Polynomial ℚ) (hf : IsIdentity f) (hp : IsPrimitive f)
    (hs : (1 + ε) * ((geometricRootCount (fun i ↦
      (f i).map (algebraMap ℚ (AlgebraicClosure ℚ))) : ℝ) - 2) < maxCoordinateDegree f) :
    (∀ j, PolynomialImage.degree (fun i ↦ (f i).map (algebraMap ℚ qbar)) j =
      maxCoordinateDegree f) ∧ MvPolynomial.aeval (fun i : Fin n ↦ f i.succ) P = 0 ∧
      ∀ h3 : n = 3, IsPlaneComponent
        (fun i ↦ (f (Fin.cast (by omega) i)).map (algebraMap ℚ qbar)) (h3 ▸ P) := by
  have hv := forced_rational n hn ε hε P hP hhom hbound f hf hs
  refine ⟨fun j ↦ ((primitive_degree hf j).2).mp hp, hv, ?_⟩
  rintro rfl
  let g := Polynomial.mapAlgHom (Algebra.ofId ℚ qbar)
  apply isPlaneComponent_of_aeval (hf.extension (L := qbar)).1 hP hhom
  have h := MvPolynomial.comp_aeval_apply (f := fun i : Fin 3 ↦ f i.succ) g P
  rw [hv, map_zero] at h
  exact h.symm

end AbcDConjecture.Identities
