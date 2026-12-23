/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
import all AbcDConjecture.Geometry.LogDet.Divide
import AbcDConjecture.Geometry.LogDet.GenericSection
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Tactic.FieldSimp

/-! # Extending the rational quotient section in Theorem 7.1 -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AbcDConjecture.Extended

open LogDet
open scoped LogDet
open Vojta.Comparison (coord isLine_iff_exists_representation represents_sheaf)
open Vojta.Geometry.Bridge (sheaf)

/-- In the surface estimate in the proof of Theorem 7.1, a rational tensor quotient extends to a
nonzero section of the actual line bundle when its coefficient is regular in every stalk frame. -/
public theorem tensor_quotient_of_stalk
    {V : Scheme.{0}} [IsIntegral V] (A L : V.Modules) (hA : Vojta.IsLine A) (hL : Vojta.IsLine L)
    (θ : A.presheaf.stalk (genericPoint V)) (s : L.presheaf.stalk (genericPoint V))
    (hθ : θ ≠ 0) (hs : s ≠ 0) (Q : V.functionField) (hQ : Q ≠ 0) (T : ℕ)
    (hreg : ∀ (p : V) (a : frameCoord A p) (e : frameCoord L p) (α β : V.functionField),
      θ = α • genericOfStalk A p (a.symm 1) → s = β • genericOfStalk L p (e.symm 1) →
      Q * α ^ T / β ∈ Set.range (algebraMap (V.presheaf.stalk p) V.functionField)) :
    ∃ Li : V.Modules, Vojta.IsLine Li ∧
      Nonempty (Vojta.tensor L Li ≅ SheafOfModules.unit V.ringCatSheaf) ∧
      ∃ t : Γ(Vojta.tensor (Vojta.tensorPow A T) Li, ⊤), t ≠ 0 := by
  obtain ⟨A', hA'⟩ := isLine_iff_exists_representation.mp hA
  obtain ⟨L', hL'⟩ := isLine_iff_exists_representation.mp hL
  let Li := sheaf L'⁻¹
  let N := Vojta.tensor (Vojta.tensorPow A T) Li
  have hN' := (hA'.pow T).mul (represents_sheaf L'⁻¹)
  have hN : Vojta.IsLine N := hN'.line
  obtain ⟨hLi, heval⟩ := hL'.tensor_inverse
  obtain ⟨iA⟩ := hA'
  obtain ⟨iL⟩ := hL'
  obtain ⟨iN⟩ := hN'
  -- Form the rational section in the generic frames of the three presentations.
  let η := genericPoint V
  let gA := coord iA η
  let gL := coord iL η
  let gN := coord iN η
  let F := Q * (gA θ) ^ T / gL s
  have hF : F ≠ 0 :=
    div_ne_zero (mul_ne_zero hQ (pow_ne_zero T (gA.map_ne_zero_iff.mpr hθ)))
      (gL.map_ne_zero_iff.mpr hs)
  let r := gN.symm F
  have hr : r ≠ 0 := gN.symm.map_ne_zero_iff.mpr hF
  have hregular (p : V) : ∃ v : N.presheaf.stalk p, genericOfStalk N p v = r := by
    let a := coord iA p
    let e := coord iL p
    let f := coord iN p
    let dA := gA (genericOfStalk A p (a.symm 1))
    let dL := gL (genericOfStalk L p (e.symm 1))
    have hdA : dA ≠ 0 := gA.map_ne_zero_iff.mpr (generic_frame_ne_zero hA p a)
    have hdL : dL ≠ 0 := gL.map_ne_zero_iff.mpr (generic_frame_ne_zero hL p e)
    have hα : θ = (gA θ / dA) • genericOfStalk A p (a.symm 1) := by
      apply gA.injective
      rw [LinearEquiv.map_smul, smul_eq_mul]
      exact (div_mul_cancel₀ _ hdA).symm
    have hβ : s = (gL s / dL) • genericOfStalk L p (e.symm 1) := by
      apply gL.injective
      rw [LinearEquiv.map_smul, smul_eq_mul]
      exact (div_mul_cancel₀ _ hdL).symm
    obtain ⟨z, hz⟩ := hreg p a e _ _ hα hβ
    have hf : gN (genericOfStalk N p (f.symm 1)) = dA ^ T / dL :=
      quotient_frame_transition T iA iL iN p
    refine ⟨f.symm z, gN.injective ?_⟩
    rw [generic_coord_eq gN p f, f.apply_symm_apply, hf, gN.apply_symm_apply, hz]
    change (Q * (gA θ / dA) ^ T / (gL s / dL)) * (dA ^ T / dL) = F
    rw [div_pow]
    dsimp only [F]
    field_simp
  obtain ⟨t, _, ht⟩ := globalOfStalk N (genericOfStalk_injective hN) r hregular
  exact ⟨Li, hLi, heval, t, ht hr⟩

end AbcDConjecture.Extended
