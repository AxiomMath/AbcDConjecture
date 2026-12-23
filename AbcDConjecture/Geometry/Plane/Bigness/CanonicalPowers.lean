/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Bigness.CanonicalDegree
public import AbcDConjecture.Geometry.Plane.Bigness.Growth
public import AbcDConjecture.Geometry.Plane.Bigness.RationalFrame
public import AbcDConjecture.Geometry.Plane.SmoothPlaces
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Bigness from rational powers of the canonical frame

The local order formula for a rational differential, the lower Hurwitz bound and weak Riemann–Roch
give bigness once the canonical tensor powers are identified in their generic and closed-point
stalks.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]

noncomputable local instance (L : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (L.presheaf.stalk x : Type) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (M := L.val) x

/-- Comparison data for tensor powers of a canonical line: taking the rational `n`th power is
homogeneous of degree `n`, is nonzero on `dt`, and sends `dz` for a uniformizer to the image of a
local generator. This is stated for the actual sheaves `Vojta.tensorPow L n`. -/
@[expose] def HasCanonicalPowerFrames (π : X ⟶ Spec (.of k)) (L : X.Modules) : Prop :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let F : Type := X.functionField
  ∀ (t : F), Nonconstant k t → ∀ n : ℕ, 0 < n →
    let M := Vojta.tensorPow L n
    Vojta.IsLocallyFreeOfRank M 1 ∧
    ∃ ψ : KaehlerDifferential k F → M.presheaf.stalk (genericPoint X),
      ψ (KaehlerDifferential.D k F t) ≠ 0 ∧
      (∀ (a : F) δ, ψ (a • δ) = a ^ n • ψ δ) ∧
      ∀ (p : {x : X // IsClosed ({x} : Set X)}) (P : Place k F) (z : F),
        (∀ a : F, P.Reg a ↔ a ∈ Set.range (algebraMap (X.presheaf.stalk p.1) F)) →
        P.ord z = 1 →
        ∃ w : M.presheaf.stalk p.1,
          ψ (KaehlerDifferential.D k F z) = toGeneric M p.1 w ∧
          ∀ u : M.presheaf.stalk p.1, ∃ a : X.presheaf.stalk p.1, u = a • w

/-- On a smooth projective curve of genus at least two, the canonical power comparison
and lower Hurwitz and Riemann–Roch imply bigness. -/
theorem big_of_genus_ge_two [CharZero k] [IsAlgClosed k] [FunctionFieldTheory.{0, 0} k]
    (π : X ⟶ Spec (.of k)) [Smooth π] (hp : Vojta.Projective π)
    (hdim : topologicalKrullDim X = 1) (L : X.Modules) (hframes : HasCanonicalPowerFrames π L)
    (hg : letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
          letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
          2 ≤ genus k (X.functionField : Type)) : Vojta.Big π L := by
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  obtain ⟨hcurve, ⟨e, hreg⟩, hdiff⟩ := smooth_curve_places π hp hdim
  let : IsCurve k (X.functionField : Type) := hcurve
  obtain ⟨t, ht, _⟩ := IsCurve.exists_nonconstant_finite (k := k) (F := (X.functionField : Type))
  obtain ⟨D, hD, hdeg⟩ := exists_differentialDivisor ht
  have hdeg' : 2 ≤ deg D := by
    have hg' : (2 : ℤ) ≤ (genus k (X.functionField : Type) : ℤ) := by exact_mod_cast hg
    linarith only [hg', hdeg]
  apply big_of_riemannSpaces π L hdim D hdeg' (fun n ↦ rr_lower (n • D))
  intro n hn
  obtain ⟨hL, ψ, hψ, hhom, hlocal⟩ := hframes t ht n hn
  apply le_of_eq (ell_eq_sections_of_rationalFrame π _ hL hdim (n • D) e hreg _ hψ ?_)
  intro p
  obtain ⟨z, hz⟩ := (e p).exists_ord_one
  obtain ⟨b, hb, hv⟩ := hdiff t ht (e p) z hz
  obtain ⟨w, hw, hgen⟩ := hlocal p (e p) z (hreg p) hz
  have he := congrArg ψ hb
  rw [hhom, hw] at he
  have hb' : b ^ n ≠ 0 := by
    intro eq
    exact hψ (by rw [he, eq, zero_smul])
  refine ⟨b ^ n, w, hb', he, ?_, hgen⟩
  change (e p).ord (b ^ n) = (n : ℤ) * D (e p)
  rw [Place.ord_pow, hv, hD]

end AbcDConjecture.Plane
