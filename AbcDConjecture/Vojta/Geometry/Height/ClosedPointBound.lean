/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Statements

/-!
# The closed-point form of the truncated height bound

The height representatives and degree cutoff are chosen before the exceptional set. The field
of values of a closed point carries its induced base-field structure, so that the count is the
one for the given arithmetic model, without a second reduction or counting construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)

namespace AbcDConjecture.Vojta.Geometry

/-- Count a field-valued point using the algebra structure induced by its composite with the
base projection. This permits the height inequality to quantify over all scheme-valued points
without choosing an algebra structure in advance. -/
def countingValue {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {X : Scheme.{0}} {π : X ⟶ Spec (.of K)} (M : Vojta.CountingModel π) (D : Set X)
    (x : pt X F) : ℝ :=
  letI := (Spec.preimage (x.hom ≫ π)).hom.toAlgebra
  Vojta.count M D ⟨x.hom, (Spec.map_preimage _).symm⟩

/-- On a point over a specified field extension, inducing the algebra structure recovers the
original count. -/
theorem countingValue_eq {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [alg : Algebra K F] {X : Scheme.{0}} {π : X ⟶ Spec (.of K)} (M : Vojta.CountingModel π)
    (D : Set X) (x : Vojta.Pt π F) : countingValue M D ⟨x.val⟩ = Vojta.count M D x := by
  have he : (Spec.preimage (x.val ≫ π)).hom.toAlgebra = alg := by
    rw [x.property, Spec.algebraMap, Spec.preimage_map]
    exact toAlgebra_algebraMap
  have aux (a : Algebra K F) (e : a = alg) (y : @Vojta.Pt X K _ π F _ a) (h : y.val = x.val) :
      @Vojta.count X K _ _ π F _ _ a M D y = @Vojta.count X K _ _ π F _ _ alg M D x := by
    subst a
    rw [Subtype.ext h]
  exact aux _ he ⟨x.val, (Spec.map_preimage _).symm⟩ rfl

/-- The closed-point truncated height bound on a smooth proper integral scheme over a number
field, for a reduced normal crossings boundary and an arbitrary big framed line. -/
def ClosedPointTruncatedBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of K)) [IsIntegral X] [Smooth π] [IsProper π]
    (D : Set X) (_ : NC π D) (M : Vojta.CountingModel π)
    (A : Line X) (_ : Big A)
    (hK hA : X → ℝ) (_ : IsWeil (logCanonical π D) hK) (_ : IsWeil A hA)
    (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ D ⊆ Z ∧
      ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F) [Mono x.hom],
        x.support ∉ Z → Module.finrank ℚ F ≤ r * Module.finrank ℚ K →
          hK x.support ≤
            Vojta.normalizedLogDiscriminant F + countingValue M D x + ε * hA x.support + C

end AbcDConjecture.Vojta.Geometry
