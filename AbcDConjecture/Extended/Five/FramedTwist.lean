/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Representation
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions

/-! # Effectivity and padding the cubic twist of Theorem 7.1 -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)

namespace AbcDConjecture.Extended

open Transcendence.LineBundle Vojta.Comparison

/-- A genuine nonzero quotient section gives framed effectivity and can be multiplied up to higher
twist exponents in the presence of a volume section, as used in the proof of Theorem 7.1. -/
public theorem framed_eff_and_pad {X : Scheme.{0}} [IsIntegral X]
    {a l : Line X} {A L B : X.Modules} (ha : Vojta.Comparison.Represents a A)
    (hl : Vojta.Comparison.Represents l L) (hB : Vojta.IsLine B)
    (hLB : Nonempty (Vojta.tensor L B ≅ SheafOfModules.unit X.ringCatSheaf))
    (t : ℕ) (s : Γ(Vojta.tensor (Vojta.tensorPow A t) B, ⊤)) (hs : s ≠ 0) :
    Vojta.Geometry.Eff (a ^ t / l) ∧ ∀ θ : Γ(A, ⊤), θ ≠ 0 → ∀ m ≥ t,
      ∃ Li : X.Modules, Vojta.IsLine Li ∧
        Nonempty (Vojta.tensor L Li ≅ SheafOfModules.unit X.ringCatSheaf) ∧
        ∃ z : Γ(Vojta.tensor (Vojta.tensorPow A m) Li, ⊤), z ≠ 0 := by
  have heff {c : Line X} {M : X.Modules} (hc : Represents c M)
      (v : Γ(M, ⊤)) (hv : v ≠ 0) : Vojta.Geometry.Eff c := by
    obtain ⟨e⟩ := hc
    have hr := raw_reg e v
    exact ⟨_, hr, genericPoint X,
      Vojta.Geometry.Numerical.gen_unit_of_ne hr ((raw_ne_zero e v).mpr hv)⟩
  obtain ⟨b, hb⟩ := isLine_iff_exists_representation.mp hB
  obtain ⟨eLB⟩ := hLB
  have hunit := ((hl.mul hb).trans eLB).isomorphic (represents_unit X)
  have hinv : b.Isomorphic l⁻¹ := by
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, mul_one] using
      (Isomorphic.refl l⁻¹).mul hunit
  have ht : Vojta.Geometry.Eff (a ^ t / l) := by
    rw [div_eq_mul_inv]
    exact (heff ((ha.pow t).mul hb) s hs).of_isomorphic ((Isomorphic.refl (a ^ t)).mul hinv)
  refine ⟨ht, fun θ hθ m hm => ?_⟩
  have hpad : Vojta.Geometry.Eff (a ^ m / l) := by
    rw [← Nat.sub_add_cancel hm, pow_add, mul_div_assoc]
    exact ((heff ha θ hθ).pow (m - t)).mul ht
  obtain ⟨_, hz, x, hx⟩ := hpad
  exact hl.nonzero_section_twist ha m hz (fun e => hx.ne_zero (congrFun e x))

end AbcDConjecture.Extended
