/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Places.Center
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.Basic

/-!
# A uniformizer generates local differentials

The normalized uniformizer derivation identifies local differentials with the regular multiples of
the uniformizer differential in the generic Kähler line.
-/

public section

open AbcDConjecture.Vojta.Unbounded.Four

namespace AbcDConjecture.Plane

variable {k F A : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]
  [IsCurve k F]

/-- A nonconstant function has nonzero differential in the curve's function field. -/
theorem differential_ne_zero {t : F} (ht : Nonconstant k t) :
    KaehlerDifferential.D k F t ≠ 0 := by
  obtain ⟨δ, hδ, _⟩ := LogDet.exists_parameter_derivation ht
  intro he
  have e := congrArg (fun w ↦ δ.liftKaehlerDifferential w) he
  rw [Derivation.liftKaehlerDifferential_comp_D, map_zero, hδ] at e
  exact one_ne_zero e

/-- For a formally smooth valuation ring of the curve, the differential of an element of order
one is a free generator of its module of differentials. -/
theorem uniformizer_differential_generates [CommRing A] [IsDomain A] [Algebra k A] [Algebra A F]
    [IsScalarTower k A F] [IsFractionRing A F] [Algebra.FormallySmooth k A]
    (P : Place k F) (hreg : ∀ x : F, P.Reg x ↔ x ∈ Set.range (algebraMap A F))
    (z : A) (hz : P.ord (algebraMap A F z) = 1) :
    Function.Bijective (LinearMap.toSpanSingleton A (KaehlerDifferential k A)
      (KaehlerDifferential.D k A z)) := by
  let u := algebraMap A F z
  let m := KaehlerDifferential.map k k A F
  have hm : Function.Injective m := by
    have hl : IsLocalizedModule (nonZeroDivisors A) m :=
      KaehlerDifferential.isLocalizedModule_map k A F (nonZeroDivisors A)
    refine (IsLocalizedModule.injective_iff_isRegular (nonZeroDivisors A) m).mpr fun a ↦ ?_
    exact smul_right_injective _ (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
  obtain ⟨δ, hδ, _, hδreg, _⟩ := LogDet.exists_uniformizer_derivation P u hz
  let d := KaehlerDifferential.D k F
  let l := δ.liftKaehlerDifferential
  have hl (f : F) : l (d f) = δ f := δ.liftKaehlerDifferential_comp_D f
  have hlu : l (d u) = 1 := (hl u).trans hδ
  have hl_eq (w : KaehlerDifferential k F) : w = l w • d u := by
    suffices ∀ f : Module.Dual F (KaehlerDifferential k F), f w = f (l w • d u) by
      apply sub_eq_zero.mp
      apply LinearMap.eval_separatingLeft (R := F)
      intro f
      change f (w - l w • d u) = 0
      rw [map_sub, this f, sub_self]
    intro f
    let E := f.compDer d
    have hu : Nonconstant k u := P.nonconstant_of_ord_ne (hz.trans_ne (by decide))
    have hE : E = E u • δ := LogDet.derivation_eq_smul_of_normalized hu hδ E
    have he : f = E u • l := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      change E a = E u • l (d a)
      rw [hl]
      exact congrArg (fun (D : Derivation k F F) ↦ D a) hE
    simp only [he, map_smul, LinearMap.smul_apply, hlu, smul_eq_mul, mul_comm, one_mul]
  have him (w : KaehlerDifferential k A) : l (m w) ∈ Set.range (algebraMap A F) := by
    let j : KaehlerDifferential k A →ₗ[A] F := (l.restrictScalars A).comp m
    let S : Submodule A F := LinearMap.range (Algebra.linearMap A F)
    have he : S.comap j = ⊤ := by
      apply top_unique
      rw [← KaehlerDifferential.span_range_derivation]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change l (m (KaehlerDifferential.D k A a)) ∈ Set.range (algebraMap A F)
      rw [KaehlerDifferential.map_D, hl]
      exact (hreg _).mp (hδreg _ ((hreg _).mpr ⟨a, rfl⟩))
    have hw : w ∈ S.comap j := he.symm ▸ Submodule.mem_top
    exact hw
  refine ⟨?_, ?_⟩
  · intro a b hab
    have h := congrArg (fun w ↦ l (m w)) hab
    change l (m (a • KaehlerDifferential.D k A z)) = l (m (b • KaehlerDifferential.D k A z)) at h
    apply IsFractionRing.injective A F
    have hval (c : A) : l (m (c • KaehlerDifferential.D k A z)) = algebraMap A F c := by
      rw [m.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul F c, l.map_smul, hlu,
        smul_eq_mul, mul_one]
    exact (hval a).symm.trans (h.trans (hval b))
  · intro w
    obtain ⟨a, ha⟩ := him w
    refine ⟨a, hm ?_⟩
    change m (a • KaehlerDifferential.D k A z) = m w
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul F a, ha]
    exact (hl_eq (m w)).symm

section Scheme

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

variable {X : Scheme.{0}}

omit [CharZero k] [IsAlgClosed k] in
/-- The structural algebra of a stalk of a smooth scheme over a field is formally smooth. -/
theorem formallySmooth_curveStalk (π : X ⟶ Spec (.of k)) [Smooth π] (p : X) :
    letI : Algebra k (X.presheaf.stalk p) := (curveStalkBaseHom π p).hom.toAlgebra
    Algebra.FormallySmooth k (X.presheaf.stalk p) := by
  let : Algebra k (X.presheaf.stalk p) := (curveStalkBaseHom π p).hom.toAlgebra
  apply RingHom.formallySmooth_algebraMap.mp
  have hsm : (π.stalkMap p).hom.FormallySmooth := by
    apply Scheme.Hom.mem_smoothLocus.mp
    rw [π.smoothLocus_eq_top]
    trivial
  let s := (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).presheaf.germ ⊤ (π p) trivial
  have hs : IsIso s := by
    have he : IsIso ((Spec (.of k)).presheaf.germ ⊤ (π p) trivial) := by
      rw [Subsingleton.elim (π p) (closedPoint k), ← ΓSpecIso_hom_stalkClosedPointIso_inv]
      infer_instance
    dsimp [s]
    infer_instance
  have e : curveStalkBaseHom π p = s ≫ π.stalkMap p := by
    exact congrArg (fun h ↦ (Scheme.ΓSpecIso (.of k)).inv ≫ h)
      (π.germ_stalkMap ⊤ p trivial).symm
  change (curveStalkBaseHom π p).hom.FormallySmooth
  rw [e]
  exact (RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso s)).comp hsm

/-- The local Kähler differential of a uniformizer is a free generator and maps to its rational
Kähler differential in the function field. -/
theorem smooth_curve_uniformizer_frame [IsIntegral X]
    (π : X ⟶ Spec (.of k)) [Smooth π] (p : X) :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    letI : Algebra k (X.presheaf.stalk p) := (curveStalkBaseHom π p).hom.toAlgebra
    IsCurve k (X.functionField : Type) → ∀ (P : Place k X.functionField) (z : X.functionField),
      (∀ q : X.functionField,
        P.Reg q ↔ q ∈ Set.range (algebraMap (X.presheaf.stalk p) X.functionField)) → P.ord z = 1 →
      ∃ a : X.presheaf.stalk p, algebraMap (X.presheaf.stalk p) X.functionField a = z ∧
        Function.Bijective (LinearMap.toSpanSingleton (X.presheaf.stalk p)
          (KaehlerDifferential k (X.presheaf.stalk p)) (KaehlerDifferential.D k _ a)) := by
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let : Algebra k (X.presheaf.stalk p) := (curveStalkBaseHom π p).hom.toAlgebra
  intro hc P z hreg hz
  let : IsCurve k (X.functionField : Type) := hc
  have : IsScalarTower k (X.presheaf.stalk p) (X.functionField : Type) := by
    apply IsScalarTower.of_algebraMap_eq'
    exact (congrArg CommRingCat.Hom.hom (curveStalkBaseHom_comp π p)).symm
  have : Algebra.FormallySmooth k (X.presheaf.stalk p) := formallySmooth_curveStalk π p
  have hz' : P.Reg z := by
    change 0 ≤ P.ord z
    rw [hz]
    decide
  obtain ⟨a, rfl⟩ := (hreg z).mp hz'
  exact ⟨a, rfl, uniformizer_differential_generates P hreg a hz⟩

end Scheme

end AbcDConjecture.Plane
