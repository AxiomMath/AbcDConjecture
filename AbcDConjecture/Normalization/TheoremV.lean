/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Normalization.Count
public import AbcDConjecture.Normalization.Discriminant
public import AbcDConjecture.Normalization.Heights
public import AbcDConjecture.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.Counting
import AbcDConjecture.Vojta.Comparison.ModelChange
import AbcDConjecture.Vojta.Geometry.Counting.Model
import AbcDConjecture.Vojta.Geometry.HeightAndFiniteness
import Mathlib.Tactic.Linarith

/-! # Theorem V: the bounded-degree inequality relative to the ground field -/

public section

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField
open AbcDConjecture.Vojta

namespace AbcDConjecture.Normalization

attribute [local instance] FieldOfDefinition.num

/-- Theorem V (§2). For any finite part `S` of the set of excluded places (all archimedean
places are excluded), a single proper closed set works on every proper model over the `S`-integers.
The count, the discriminant and both heights are normalized over `k`. -/
theorem vojta_relative {k : Type} [Field k] [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k)))
    {X : Scheme.{0}} (π : X ⟶ Spec (.of k)) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (hD : HasNormalCrossings D) (A : X.Modules) (hA : IsLine A)
    (hbig : Big π A) (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (M : CountingModel π), M.S₀ = S → ∀ h_KD h_A : AlgPt π → ℝ,
        RelativeWeil (logCanonicalBundle π D) h_KD → RelativeWeil A h_A →
          ∃ C : ℝ, ∀ x : AlgPt π,
            let P := Geometry.Point.fieldOfDefinition x
            x.val (IsLocalRing.closedPoint _) ∉ Z → Module.finrank k P.F ≤ r →
              h_KD x - ε * h_A x - C ≤
                relativeCount M D.support P.desc + relativeLogDiscriminant k P.F := by
  obtain ⟨M₀, -⟩ := Geometry.Model.exists_reductionModel π S
  obtain ⟨Z, hZc, hZp, hDZ, bound⟩ :=
    Geometry.truncatedInequality X π D hD A hA hbig M₀ r hr ε hε
  refine ⟨Z, hZc, hZp, hDZ, ?_⟩
  intro M _ h_KD h_A h₁ h₂
  obtain ⟨b, hb⟩ := bound _ _ ((relativeWeil_iff _).mp h₁) ((relativeWeil_iff _).mp h₂)
  obtain ⟨B, hB⟩ := Comparison.changeCount M₀ M D.support D.support.isClosed
  let q : ℝ := Module.finrank ℚ k
  have hq : 0 < q := Nat.cast_pos.mpr Module.finrank_pos
  refine ⟨q * (b + B) + Real.log |(discr k : ℝ)|, ?_⟩
  intro x P hx hrank
  have h := hb x P hx hrank
  have hd : P.desc.val (IsLocalRing.closedPoint _) ∉ D.support := by
    rw [Comparison.supp_desc]
    exact fun hy => hx (hDZ hy)
  have hc := hB P.desc hd
  change h_KD x / q ≤ _ + _ + ε * (h_A x / q) + b at h
  have hh := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_div_cancel₀ _ hq.ne'] at hh
  change _ ≤ relativeCount M D.support P.desc + relativeLogDiscriminant k P.F
  rw [relativeCount_eq]
  have hdisc := discriminant_tower k P.F
  change q * _ = _ at hdisc
  change _ ≤ q * _ + _
  have ha : q * (h_A x / q) = h_A x := mul_div_cancel₀ _ hq.ne'
  linarith only [hh, hdisc, mul_le_mul_of_nonneg_left (abs_le.mp hc).2 hq.le,
    congrArg (ε * ·) ha]

end AbcDConjecture.Normalization
