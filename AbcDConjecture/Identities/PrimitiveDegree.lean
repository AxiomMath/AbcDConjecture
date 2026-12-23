/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.Definitions
public import AbcDConjecture.Remarks.Reparametrization
public import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Remarks.Reparametrization.PolynomialRelation
import AbcDConjecture.Identities.IdentityExtension
import AbcDConjecture.Identities.IndexExtension
import AbcDConjecture.Identities.LurothDescent

/-! # Primitive identities and the geometric hyperplane degree (Lemma 5.1) -/

public section

namespace AbcDConjecture.Identities

open AbcDConjecture.Transcendence (qbar)

/-- Lemma 5.1: the geometric image degree always divides the coordinate degree, with equality
precisely for parametrizations primitive over the rationals. -/
theorem primitive_degree {ι : Type*} [Fintype ι] {f : ι → Polynomial ℚ}
    (hf : IsIdentity f) (j : ι) :
    letI : Nonempty ι := ⟨j⟩
    let m := PolynomialImage.degree (fun i ↦ (f i).map (algebraMap ℚ qbar)) j
    m ∣ maxCoordinateDegree f ∧ (IsPrimitive f ↔ m = maxCoordinateDegree f) := by
  let : Nonempty ι := ⟨j⟩
  let F := fun i ↦ (f i).map (algebraMap ℚ qbar)
  let m := PolynomialImage.degree F j
  let e := Module.finrank (PolynomialImage.field f j) (RatFunc ℚ)
  change m ∣ maxCoordinateDegree f ∧ (IsPrimitive f ↔ m = maxCoordinateDegree f)
  obtain ⟨hF, hD, hpos⟩ := hf.extension (L := qbar)
  obtain ⟨he, hdeg, -⟩ := (polynomialParametrization_reparametrization F j
    hF.1 hF.2.2.1 hF.2.2.2).1.2
  have hidx : e = Module.finrank (PolynomialImage.field F j) (RatFunc qbar) :=
    index_extension f j
  have h : maxCoordinateDegree f = e * m := hD.symm.trans (hdeg.trans (by rw [hidx]))
  have hepos : 0 < e := hidx ▸ he
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by simp [h, hm] at hpos
  refine ⟨⟨e, h.trans (Nat.mul_comm ..)⟩, ?_⟩
  change (¬ IsImprimitive f) ↔ _
  rw [imprimitive_iff_lt_index hf j]
  change (¬ 1 < e) ↔ m = maxCoordinateDegree f
  constructor
  · intro hn
    simpa [show e = 1 by omega] using h.symm
  · intro hm
    have heq : 1 * m = e * m := by simpa only [one_mul] using hm.trans h
    have : 1 = e := Nat.eq_of_mul_eq_mul_right hmpos heq
    omega

end AbcDConjecture.Identities
