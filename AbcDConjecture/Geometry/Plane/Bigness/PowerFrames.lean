/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Bigness.CanonicalPowers
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.RingSh.SchemeModules
public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Statements
import all AbcDConjecture.Geometry.Plane.Bigness.CanonicalPowers
import AbcDConjecture.Geometry.Plane.Bigness.GenericSections
import AbcDConjecture.Geometry.Plane.Bigness.UniformizerFrame
import AbcDConjecture.Geometry.Plane.Bigness.VolumeFrames
import AbcDConjecture.Geometry.Plane.Places.FieldOne
import AbcDConjecture.Transcendence.Geo.ModSh.Exterior
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.Cotangent
import AbcDConjecture.Vojta.Geometry.Logarithmic.JacobianScalar
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import all AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Sober

/-! # Canonical power frames from framed line presentations -/

public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.AlgebraicGeometry.Scheme (Line modFunctor)
open AbcDConjecture.Vojta.Comparison (Represents coord raw raw_coord raw_regOn lift_section)
open AbcDConjecture.Vojta.Geometry.Bridge (sheaf)
open AbcDConjecture.Vojta.Unbounded.Four (Nonconstant Place)

namespace AbcDConjecture.Plane

variable {X : Scheme.{0}} {M : X.Modules} {A : Line X}

/-- In presentations by a line and its power, taking an `n`th power of a stalk vector amounts
 totaking the `n`th power of its coordinate. -/
def presentedStalkPower {n : ℕ} (e : M ≅ sheaf A)
    (en : Vojta.tensorPow M n ≅ sheaf (A ^ n)) (x : X) (v : M.presheaf.stalk x) :
    (Vojta.tensorPow M n).presheaf.stalk x :=
  (coord en x).symm (coord e x v ^ n)

@[simp] theorem coord_presentedStalkPower {n : ℕ} (e : M ≅ sheaf A)
    (en : Vojta.tensorPow M n ≅ sheaf (A ^ n)) (x : X) (v : M.presheaf.stalk x) :
    coord en x (presentedStalkPower e en x v) = coord e x v ^ n :=
  (coord en x).apply_symm_apply _

open scoped Vojta.Comparison

private theorem presentedStalkPower_smul {n : ℕ} (e : M ≅ sheaf A)
    (en : Vojta.tensorPow M n ≅ sheaf (A ^ n)) (x : X) (a : X.presheaf.stalk x)
    (v : M.presheaf.stalk x) :
    presentedStalkPower e en x (a • v) = a ^ n • presentedStalkPower e en x v := by
  apply (coord en x).injective
  simp only [coord_presentedStalkPower, map_smul, smul_eq_mul, mul_pow]

private theorem presentedStalkPower_generates {n : ℕ} (e : M ≅ sheaf A)
    (en : Vojta.tensorPow M n ≅ sheaf (A ^ n)) (x : X) (v : M.presheaf.stalk x)
    (hv : ∀ w : M.presheaf.stalk x, ∃ a : X.presheaf.stalk x, w = a • v)
    (w : (Vojta.tensorPow M n).presheaf.stalk x) :
    ∃ a : X.presheaf.stalk x, w = a • presentedStalkPower e en x v := by
  obtain ⟨b, hb⟩ := hv ((coord e x).symm 1)
  have hunit : IsUnit (coord e x v) := by
    apply isUnit_iff_dvd_one.mpr
    refine ⟨b, ?_⟩
    simpa only [LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul, mul_comm] using
      congrArg (coord e x) hb
  obtain ⟨c, hc⟩ := (hunit.pow n).exists_right_inv
  refine ⟨coord en x w * c, (coord en x).injective ?_⟩
  rw [map_smul, smul_eq_mul, coord_presentedStalkPower, mul_assoc, mul_comm c, hc, mul_one]

/-- The power defined using the actual framed line presentations commutes with passage from
a local stalk to the generic stalk. This holds for any two presentation isomorphisms. -/
theorem presentedStalkPower_toGeneric [IsIntegral X] {n : ℕ} (e : M ≅ sheaf A)
    (en : Vojta.tensorPow M n ≅ sheaf (A ^ n)) (x : X) (v : M.presheaf.stalk x) :
    presentedStalkPower e en (genericPoint X) (toGeneric M x v) =
      toGeneric (Vojta.tensorPow M n) x (presentedStalkPower e en x v) := by
  obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq v
  obtain ⟨t, ht⟩ := lift_section en ((raw_regOn e s).pow n)
  have hpow (y : X) (hy : y ∈ U) :
      presentedStalkPower e en y (M.presheaf.germ U y hy s) =
        (Vojta.tensorPow M n).presheaf.germ U y hy t := by
    apply (coord en y).injective
    rw [coord_presentedStalkPower, raw_coord, raw_coord, ht y hy]
    rfl
  rw [hpow x hx, toGeneric_germ, toGeneric_germ, hpow]

private theorem rank_one_of_presentation (e : M ≅ sheaf A) : Vojta.IsLocallyFreeOfRank M 1 := by
  intro x
  obtain ⟨u, hu⟩ := A.exists_frame x
  obtain ⟨U, hx, hU⟩ := AbcDConjecture.Transcendence.Sheets.RegAt.exists_regOn hu
  obtain ⟨s, hs⟩ := lift_section e (U := U) hU
  refine ⟨U, hx, fun _ => s, fun y hy => ?_⟩
  have hu' : IsUnit (u.val y : X.presheaf.stalk y) := Pi.isUnit_iff.mp u.isUnit y
  let mulU : (X.presheaf.stalk y : Type) ≃ₗ[X.presheaf.stalk y] (X.presheaf.stalk y : Type) :=
    LinearEquiv.smulOfUnit hu'.unit
  let b := (Module.Basis.singleton (Fin 1) (X.presheaf.stalk y)).map
    (mulU.trans (coord e y).symm)
  refine ⟨b, fun i => (coord e y).injective ?_⟩
  rw [raw_coord, hs y hy]
  simp [b, mulU, LinearEquiv.smulOfUnit]

variable {k : Type} [Field k] [IsIntegral X]

/-- Degree-one comparison with rational differentials and the local uniformizer bases. -/
@[expose] def HasCanonicalFrames (π : X ⟶ Spec (.of k)) (M : X.Modules) : Prop :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let F : Type := X.functionField
  ∃ j : KaehlerDifferential k F →ₗ[F] (M.presheaf.stalk (genericPoint X) : Type),
    Function.Injective j ∧ (∀ t : F, Nonconstant k t → KaehlerDifferential.D k F t ≠ 0) ∧
    ∀ (p : {x : X // IsClosed ({x} : Set X)}) (P : Place k F) (z : F),
      (∀ a : F, P.Reg a ↔ a ∈ Set.range (algebraMap (X.presheaf.stalk p.1) F)) →
      P.ord z = 1 →
      ∃ w : M.presheaf.stalk p.1, j (KaehlerDifferential.D k F z) = toGeneric M p.1 w ∧
        ∀ u : M.presheaf.stalk p.1, ∃ a : X.presheaf.stalk p.1, u = a • w

/-- A degree-one comparison with the native stalks suffices for all tensor powers. The
identification with differentials and the uniformizer basis are only used in degree one. -/
theorem hasCanonicalPowerFrames_of_represents (π : X ⟶ Spec (.of k))
    (hM : Represents A M) (hcompare : HasCanonicalFrames π M) :
    HasCanonicalPowerFrames π M := by
  unfold HasCanonicalPowerFrames
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  obtain ⟨j, hjinj, hj, hjloc⟩ := hcompare
  intro F t ht n _
  obtain ⟨en⟩ := hM.pow n
  obtain ⟨e⟩ := hM
  refine ⟨rank_one_of_presentation en,
    fun v => presentedStalkPower e en (genericPoint X) (j v), ?_, ?_, ?_⟩
  · intro h
    let d := KaehlerDifferential.D k (X.functionField : Type) t
    have hn : coord e (genericPoint X) (j d) ≠ 0 := by
      intro hw
      apply hj t ht
      apply hjinj
      apply (coord e (genericPoint X)).injective
      simpa only [map_zero] using hw
    apply pow_ne_zero n hn
    simpa only [coord_presentedStalkPower, map_zero] using
      congrArg (coord en (genericPoint X)) h
  · intro a v
    dsimp only
    rw [map_smul, presentedStalkPower_smul]
  · intro p P z hreg hz
    obtain ⟨w, hw, hgen⟩ := hjloc p P z hreg hz
    refine ⟨presentedStalkPower e en p.1 w, ?_, presentedStalkPower_generates e en p.1 w hgen⟩
    dsimp only
    rw [hw, presentedStalkPower_toGeneric]

open Vojta.Geometry
open scoped AbcDConjecture.Transcendence.RingSh.Realization

/-- With empty boundary the chosen log canonical sheaf is represented by the framed canonical
line itself. -/
theorem represents_empty_logCanonical [PerfectField k] (π : X ⟶ Spec (.of k)) [Smooth π] :
    Represents (canonical π) (Vojta.logCanonicalBundle π (.vanishingIdeal (.closure ∅))) := by
  let I : X.IdealSheafData := .vanishingIdeal (.closure ∅)
  have hI : Vojta.HasNormalCrossings I := (nc_empty π).parameterNC
  have hs : (I.support : Set X) = ∅ := (coe_support_boundaryIdeal ∅).trans closure_empty
  have h := Vojta.Comparison.represents_logCanonicalBundle π hI
  rw [hs, logCanonical] at h
  have hA : (canonical π * boundaryLine ∅).Isomorphic (canonical π) := by
    simpa only [mul_one] using
      (AbcDConjecture.Transcendence.LineBundle.Isomorphic.refl (canonical π)).mul boundaryLine_empty
  exact h.congr hA

/-- The actual empty-boundary log canonical tensor powers on a smooth integral curve have
rational power frames, with local generators given by powers of the uniformizer differential. -/
theorem hasCanonicalPowerFrames_empty [CharZero k] [IsAlgClosed k]
    (π : X ⟶ Spec (.of k)) [Smooth π] (hdim : topologicalKrullDim X = 1) :
    HasCanonicalPowerFrames π (Vojta.logCanonicalBundle π (.vanishingIdeal (.closure ∅))) := by
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let : Vojta.Unbounded.Four.IsCurve k (X.functionField : Type) :=
    isCurve_of_locallyOfFiniteType_dim_one π hdim
  refine hasCanonicalPowerFrames_of_represents π (represents_empty_logCanonical π) ?_
  obtain ⟨e⟩ := represents_empty_logCanonical π
  obtain ⟨c, hc, hloc⟩ := exists_canonicalVolume_frame π hdim inferInstance
  let j := (coord e (genericPoint X)).symm.toLinearMap.comp c
  refine ⟨j, (coord e (genericPoint X)).symm.injective.comp hc,
    fun _ ht => differential_ne_zero ht, ?_⟩
  intro p P z hreg hz
  obtain ⟨u, hu, huη⟩ := hloc p.1 P z hreg hz
  obtain ⟨U, hp, hU⟩ := AbcDConjecture.Transcendence.Sheets.RegAt.exists_regOn hu
  obtain ⟨s, hs⟩ := lift_section e (U := U) hU
  let N := Vojta.logCanonicalBundle π (.vanishingIdeal (.closure ∅))
  let w := N.presheaf.germ U p.1 hp s
  refine ⟨w, ?_, fun v => ?_⟩
  · have hη := (genericPoint_specializes p.1).mem_open U.isOpen hp
    apply (coord e (genericPoint X)).injective
    rw [toGeneric_germ, raw_coord, hs _ hη]
    exact ((coord e (genericPoint X)).apply_symm_apply _).trans huη.symm
  · have hw : coord e p.1 w = u.val p.1 := (raw_coord e s p.1 hp).trans (hs p.1 hp)
    have hu' : IsUnit (u.val p.1) := Pi.isUnit_iff.mp u.isUnit p.1
    obtain ⟨a, ha⟩ := hu'.exists_right_inv
    refine ⟨coord e p.1 v * a, (coord e p.1).injective ?_⟩
    rw [map_smul, smul_eq_mul, hw, mul_assoc, mul_comm a, ha, mul_one]

end AbcDConjecture.Plane
