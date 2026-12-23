/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ReferenceCharts
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sheaves.Stalks

/-! # Pulling homogeneous coordinate sections back to test schemes -/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw RegAt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap rawMap_apply)
open AbcDConjecture.Transcendence (LineBundle)
open AbcDConjecture.Vojta.Comparison (Represents coord lift_global raw_coord)

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

variable {k : Type} [Field k] {n : ℕ}

local notation "A" => homogeneousSubmodule (Fin n) k
local notation "P" => Proj A

private def coordinateForm (j : Fin n) : A 1 := ⟨X j, isHomogeneous_X k j⟩

private def linearCoeff (a : A 1) (j : Fin n) : k := a.val.coeff (Finsupp.single j 1)

private theorem linearForm_sum (a : A 1) : ∑ j, linearCoeff a j • coordinateForm j = a := by
  classical
  have ha : a.val ∈ Submodule.span k (Set.range (X : Fin n → MvPolynomial (Fin n) k)) :=
    (homogeneousSubmodule_one_eq_span_X (σ := Fin n) (R := k)) ▸ a.property
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := k)).mp ha
  have h (j : Fin n) : linearCoeff a j = c j := by
    unfold linearCoeff
    rw [← hc, coeff_sum]
    simp [coeff_single_X, mul_ite]
  apply Subtype.ext
  simpa only [h, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, coordinateForm] using hc

private def chartScalar (i : Fin n) : k →+* Γ(P, referenceChart k n i) :=
  (Proj.awayToSection A (X i)).hom.comp
    ((algebraMap (A 0) (Away A (X i))).comp (algebraMap k (A 0)))

private theorem chartLinearSection_smul_coord (i j : Fin n) (c : k) :
    chartLinearSection k n i (c • coordinateForm j) =
      chartScalar i c * chartLinearSection k n i (coordinateForm j) := by
  let e := (Proj.awayToSection A (X i)).hom
  change e (chartLinearFraction k n i (c • coordinateForm j)) =
    e (algebraMap (A 0) (Away A (X i)) (algebraMap k (A 0) c)) *
      e (chartLinearFraction k n i (coordinateForm j))
  rw [← map_mul]
  congr 1
  apply val_injective
  let S := Localization.Away (X i : MvPolynomial (Fin n) k)
  let d : Submonoid.powers (X i : MvPolynomial (Fin n) k) := ⟨X i, Submonoid.mem_powers _⟩
  simp only [val_mul, chartLinearFraction, val_mk, Localization.mk_eq_mk']
  change IsLocalization.mk' S (c • X j) d =
    algebraMap (Away A (X i)) S (algebraMap (A 0) (Away A (X i)) (algebraMap k (A 0) c)) *
      IsLocalization.mk' S (X j) d
  rw [← IsScalarTower.algebraMap_apply (A 0) (Away A (X i)) S,
    IsScalarTower.algebraMap_apply (A 0) (MvPolynomial (Fin n) k) S,
    SetLike.GradeZero.algebraMap_apply, SetLike.GradeZero.coe_algebraMap,
    IsLocalization.mul_mk'_eq_mk'_of_mul, smul_eq_C_mul]
  rfl

/-- Constants are represented at every projective stalk by the same degree-zero polynomial. -/
private def stalkScalar (x : P) : k →+* ((P).presheaf.stalk x) :=
  let p : ProjectiveSpectrum A := x
  (Proj.stalkIso' A p).symm.toRingHom.comp
    ((algebraMap (A 0) (AtPrime A p.asHomogeneousIdeal.toIdeal)).comp (algebraMap k (A 0)))

private theorem germ_chartScalar (i : Fin n) (x : P)
    (hi : x ∈ (referenceChart k n i).val) (c : k) :
    ((P).presheaf.germ _ x hi) (chartScalar i c) = stalkScalar x c := by
  let p : ProjectiveSpectrum A := x
  have h := ConcreteCategory.congr_hom (ProjectiveSpectrum.Proj.awayToSection_germ A (X i) p hi)
    (algebraMap (A 0) (Away A (X i)) (algebraMap k (A 0) c))
  exact h

private theorem reg_stalkScalar (c : k) (x : P) :
    RegAt P x (fun y ↦ stalkScalar y c) := by
  obtain ⟨i, hi⟩ := exists_mem_referenceChart k n x
  exact ⟨_, hi, chartScalar i c, fun y hy ↦ (germ_chartScalar i y hy c).symm⟩

private def rawLinear (v : Fin n → Raw P) (a : A 1) : Raw P :=
  ∑ j, (fun x ↦ stalkScalar x (linearCoeff a j)) * v j

private theorem rawLinear_reg {K : Line P} {v : Fin n → Raw P}
    (hv : ∀ j, K.Reg (v j)) (a : A 1) : K.Reg (rawLinear v a) := by
  intro x
  exact LineBundle.regAt_sum fun j _ ↦ (hv j x).left_mul' (reg_stalkScalar (linearCoeff a j) x)

private theorem rawLinear_chart {v : Fin n → Raw P} (i : Fin n) (x : P)
    (hi : x ∈ (referenceChart k n i).val)
    (hv : ∀ j, v j x = v i x * (P).presheaf.germ _ x hi
      (chartLinearSection k n i (coordinateForm j))) (a : A 1) :
    rawLinear v a x = v i x * (P).presheaf.germ _ x hi (chartLinearSection k n i a) := by
  conv_rhs => rw [← linearForm_sum a]
  change rawLinear v a x = v i x * ((P).presheaf.germ _ x hi).hom
    (chartLinearSection k n i (∑ j, linearCoeff a j • coordinateForm j))
  simp only [rawLinear, Finset.sum_apply, Pi.mul_apply, map_sum, chartLinearSection_smul_coord,
    map_mul, germ_chartScalar, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    (congrArg (stalkScalar x (linearCoeff a j) * ·) (hv j)).trans (mul_left_comm _ _ _)

private theorem rawLinear_zero (v : Fin n → Raw P) : rawLinear v 0 = 0 := by
  funext x
  simp [rawLinear, linearCoeff]

private theorem rawLinear_add (v : Fin n → Raw P) (a b : A 1) :
    rawLinear v (a + b) = rawLinear v a + rawLinear v b := by
  funext x
  simp [rawLinear, linearCoeff, add_mul, Finset.sum_add_distrib]

/-- A regular generating family with the standard chart ratios gives the complete pulled-back
linear system, using a single frame per chart and stalk. -/
private theorem sections_of_raw_coordinates {T : Scheme.{0}} (g : T ⟶ P)
    {K : Line P} {M : T.Modules} (hM : Represents (lineMap g K) M) (v : Fin n → Raw P)
    (hv : ∀ j, K.Reg (v j))
    (hu : ∀ (x : P) (i : Fin n), x ∈ (referenceChart k n i).val → IsUnit (v i x))
    (hr : ∀ (x : P) (i : Fin n) (hi : x ∈ (referenceChart k n i).val) (j : Fin n),
      v j x = v i x * (P).presheaf.germ _ x hi (chartLinearSection k n i (coordinateForm j))) :
    ∃ s : A 1 →+ Γ(M, ⊤), ∀ (z : T) (i : Fin n) (hi : g z ∈ (referenceChart k n i).val),
      letI : Module (T.presheaf.stalk z) (M.presheaf.stalk z : Type) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := T.presheaf) (M := M.val) z
      ∃ e : (M.presheaf.stalk z : Type) ≃ₗ[T.presheaf.stalk z] T.presheaf.stalk z,
        ∀ a : A 1, e (M.presheaf.germ ⊤ z trivial (s a)) =
          g.stalkMap z ((P).presheaf.germ _ (g z) hi (chartLinearSection k n i a)) := by
  obtain ⟨b⟩ := hM
  choose t ht using fun a : A 1 ↦ lift_global b ((rawLinear_reg hv a).pull g)
  have hcoord (a : A 1) (z : T) :
      coord b z (M.presheaf.germ ⊤ z trivial (t a)) = rawMap g (rawLinear v a) z :=
    (raw_coord b (t a) z trivial).trans (congrFun (ht a) z)
  refine ⟨{ toFun := t, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · refine TopCat.Presheaf.section_ext ⟨M.presheaf, Scheme.Modules.isSheaf _⟩ _ _ _ fun z _ ↦ ?_
    apply (coord b z).injective
    rw [hcoord, rawLinear_zero, map_zero, Pi.zero_apply, map_zero, map_zero]
  · intro a a'
    refine TopCat.Presheaf.section_ext ⟨M.presheaf, Scheme.Modules.isSheaf _⟩ _ _ _ fun z _ ↦ ?_
    apply (coord b z).injective
    simp only [map_add, hcoord, rawLinear_add, Pi.add_apply]
  · intro z i hi
    let h := (hu (g z) i hi).map (g.stalkMap z).hom
    refine ⟨(coord b z).trans (h.unit⁻¹.mulLeftLinearEquiv _ _), fun a ↦ ?_⟩
    change (↑(h.unit⁻¹) : T.presheaf.stalk z) * coord b z (M.presheaf.germ ⊤ z trivial (t a)) = _
    rw [hcoord, rawMap_apply, rawLinear_chart i (g z) hi (hr (g z) i hi), map_mul]
    have hcancel : ↑(h.unit⁻¹) * (g.stalkMap z).hom (v i (g z)) = 1 :=
      (congrArg ((↑(h.unit⁻¹) : T.presheaf.stalk z) * ·) h.unit_spec.symm).trans
        (Units.inv_mul h.unit)
    rw [← mul_assoc, hcancel, one_mul]

end

/-- A linear form gives a global section of the pulled coordinate line. One common frame at
each point over a standard chart reads off every section as its chart fraction. -/
public theorem charted_sections (k : Type) [Field k]
    (n : ℕ) (hn : 2 ≤ n) (H : (Proj (homogeneousSubmodule (Fin n) k)).Modules)
    (hH : Vojta.LineOf (referenceDivisor k n) H) {T : Scheme.{0}}
    (g : T ⟶ Proj (homogeneousSubmodule (Fin n) k)) :
    let A := homogeneousSubmodule (Fin n) k
    let L := (Scheme.Modules.pullback g).obj H
    ∃ s : A 1 →+ Γ(L, ⊤), ∀ (z : T) (i : Fin n) (hi : g z ∈ (referenceChart k n i).val),
      letI : Module (T.presheaf.stalk z) (L.presheaf.stalk z : Type) :=
        PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
          (R := T.presheaf) (M := L.val) z
      ∃ e : (L.presheaf.stalk z : Type) ≃ₗ[T.presheaf.stalk z] T.presheaf.stalk z,
        ∀ a : A 1, e (L.presheaf.germ ⊤ z trivial (s a)) =
          g.stalkMap z ((Proj A).presheaf.germ _ (g z) hi (chartLinearSection k n i a)) := by
  exact sections_of_raw_coordinates g ((reference_represents (n := n) k hn hH).pull g)
    (referenceRawCoord k n) (referenceRawCoord_reg k n)
    (fun x i hi ↦ (referenceRawCoord_isUnit k n i x).mpr hi)
    (fun x i hi j ↦ (referenceRawCoord_mul_germ k n i j x hi).symm)

end AbcDConjecture.Threshold
