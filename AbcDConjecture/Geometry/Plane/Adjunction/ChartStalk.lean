/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Adjunction.ChartRatios
public import AbcDConjecture.Geometry.Plane.Adjunction.CoordinateBasis
public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Geometry.Plane.SurfaceCharts
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.Algebra.Algebra.Tower
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Topology.Sheaves.CommRingCat
import Mathlib.Topology.Sheaves.Stalks

/-!
# Chart local rings and their coordinate germs

The chart stalk is a localization of the chart section ring at a prime. The chart-ring basis of
differentials induces the stalk basis over the base field.
-/

public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory MvPolynomial
open AbcDConjecture.Vojta.Geometry (spOs spOs_eq)
open scoped KaehlerDifferential

namespace AbcDConjecture.Plane.Adjunction

variable {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ) (i : Fin 4)
  (p : signedSurface n a) (hp : p ∈ chartOpen n a i)

local notation "Y" => signedSurface n a
local notation "A" => SurfaceChartRing n a i
local notation "S" => TopCat.Presheaf.stalk (C := CommRingCat) (PresheafedSpace.presheaf
  (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
    (Scheme.toLocallyRingedSpace Y)))) p
local notation "U" => chartOpen n a i

local instance : Algebra K Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop ≫
    (Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.toAlgebra

private theorem chartOpen_affine : IsAffineOpen U :=
  Proj.isAffineOpen_basicOpen _ _ (coordClass_mem i) Nat.one_pos

/-- The prime of the affine chart corresponding to the point of the surface. -/
def chartPrime : PrimeSpectrum A :=
  ((chartOpen_affine n a i).primeIdealOf ⟨p, hp⟩).comap
    (chartAlgebraIso n a i).symm.toRingEquiv.toRingHom

/-- The germ of the coordinate ratio `Xⱼ/Xᵢ` in the local ring at `p`. -/
@[expose] def chartCoordinateGerm (j : Fin 4) : S :=
  (Y).presheaf.germ U p hp (chartCoordinate n a i j)

/-- The normalized coordinate has germ one. -/
@[simp] theorem chartCoordinateGerm_self : chartCoordinateGerm n a i p hp i = 1 := by
  rw [chartCoordinateGerm, chartCoordinate_self, map_one]

private abbrev chartStalkAlgebra : Algebra A S :=
  (((Y).presheaf.germ U p hp).hom.comp
    (chartAlgebraIso n a i).symm.toRingEquiv.toRingHom).toAlgebra

private theorem chartStalkAlgebra_coordinate (j : Fin 4) :
    letI := chartStalkAlgebra n a i p hp
    algebraMap A S (surfaceChartCoordinate n a i j) = chartCoordinateGerm n a i p hp j := by
  let := chartStalkAlgebra n a i p hp
  by_cases h : j = i
  · subst j
    classical
    rw [surfaceChartCoordinate_self, map_one,
      chartCoordinateGerm_self]
  · rw [surfaceChartCoordinate_of_ne n a h, ← chartAlgebraIso_coordinate n a i ⟨j, h⟩]
    change (Y).presheaf.germ U p hp ((chartAlgebraIso n a i).symm
      (chartAlgebraIso n a i (chartCoordinate n a i j))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl

private theorem chartStalkAlgebra_isLocalization :
    letI := chartStalkAlgebra n a i p hp
    IsLocalization.AtPrime S (chartPrime n a i p hp).asIdeal := by
  let := chartStalkAlgebra n a i p hp
  let P := (chartOpen_affine n a i).primeIdealOf ⟨p, hp⟩
  let e := (chartAlgebraIso n a i).symm.toRingEquiv
  let : Algebra Γ(Y, U) S := (Y).presheaf.algebra_section_stalk ⟨p, hp⟩
  let : IsLocalization.AtPrime S P.asIdeal := (chartOpen_affine n a i).isLocalization_stalk ⟨p, hp⟩
  refine IsLocalization.of_ringEquiv_left e (M₁ := P.asIdeal.primeCompl)
    (M₂ := (chartPrime n a i p hp).asIdeal.primeCompl) ?_ ?_
  · change (Ideal.comap e.toRingHom P.asIdeal).primeCompl.map (e : A →* Γ(Y, U)) =
      P.asIdeal.primeCompl
    ext x
    change (∃ y, e y ∉ P.asIdeal ∧ e y = x) ↔ x ∉ P.asIdeal
    exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy,
      fun hx ↦ ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩⟩
  · intro x
    rfl

private theorem chartStalkAlgebra_tower :
    letI := (spOs (signedSurfaceToSpec n a) p).toAlgebra
    letI := chartStalkAlgebra n a i p hp
    @IsScalarTower K A S (Algebra.toSMul) (Algebra.toSMul) (Algebra.toSMul) := by
  let := (spOs (signedSurfaceToSpec n a) p).toAlgebra
  let := chartStalkAlgebra n a i p hp
  refine @IsScalarTower.of_algebraMap_eq K A S _ _ _ _ _ _ ?_
  intro b
  change spOs (signedSurfaceToSpec n a) p b = (Y).presheaf.germ U p hp
    ((chartAlgebraIso n a i).symm (algebraMap K A b))
  rw [AlgEquiv.commutes, spOs_eq]
  let f : CommRingCat.of K ⟶ Γ(Y, ⊤) :=
    (Scheme.ΓSpecIso (.of K)).inv ≫ (signedSurfaceToSpec n a).appTop
  let ρ : U ⟶ (⊤ : (Y).Opens) := homOfLE le_top
  change (f ≫ (Y).presheaf.germ ⊤ p trivial) b =
    (Y).presheaf.germ U p hp ((Y).presheaf.map ρ.op (f b))
  rw [CommRingCat.comp_apply]
  exact ((Y).presheaf.germ_res_apply ρ p hp (f b)).symm

/-- The local ring on the surface is the prime localization of the chart ring, over the base. -/
def chartStalkAlgEquiv :
    letI := (spOs (signedSurfaceToSpec n a) p).toAlgebra
    S ≃ₐ[K] Localization.AtPrime (chartPrime n a i p hp).asIdeal := by
  letI := (spOs (signedSurfaceToSpec n a) p).toAlgebra
  letI := chartStalkAlgebra n a i p hp
  letI := chartStalkAlgebra_tower n a i p hp
  letI := chartStalkAlgebra_isLocalization n a i p hp
  exact (IsLocalization.algEquiv (chartPrime n a i p hp).asIdeal.primeCompl S
    (Localization.AtPrime (chartPrime n a i p hp).asIdeal)).restrictScalars K

/-- The normalized coordinate maps to one in the prime localization. -/
@[simp] theorem chartStalkAlgEquiv_coordinate_self :
    chartStalkAlgEquiv n a i p hp (chartCoordinateGerm n a i p hp i) = 1 := by
  rw [chartCoordinateGerm_self, map_one]

private theorem chartRing_equation :
    algebraMap K A (a i : K) + ∑ j : {j : Fin 4 // j ≠ i},
      algebraMap K A (a j : K) * surfaceChartCoordinate n a i j ^ n = 0 := by
  let f : MvPolynomial {j : Fin 4 // j ≠ i} K :=
    C (a i : K) + ∑ j : {j : Fin 4 // j ≠ i}, C (a j : K) * X j ^ n
  let q : MvPolynomial {j : Fin 4 // j ≠ i} K →ₐ[K] A :=
    Ideal.Quotient.mkₐ K (Ideal.span {f})
  have h : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
  have hC (c : K) : q (C c) = algebraMap K A c := q.commutes c
  have hX (j : {j : Fin 4 // j ≠ i}) : q (X j) = surfaceChartCoordinate n a i j :=
    (surfaceChartCoordinate_of_ne n a j.property).symm
  simpa only [f, map_add, map_sum, map_mul, map_pow, hC, hX] using h

/-- The signed homogeneous equation holds for the normalized coordinate germs. -/
theorem chartCoordinateGerm_equation :
    ∑ j, spOs (signedSurfaceToSpec n a) p (a j : K) *
      chartCoordinateGerm n a i p hp j ^ n = 0 := by
  let := (spOs (signedSurfaceToSpec n a) p).toAlgebra
  let := chartStalkAlgebra n a i p hp
  let := chartStalkAlgebra_tower n a i p hp
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, chartCoordinateGerm_self, one_pow, mul_one]
  change algebraMap K S (a i : K) + ∑ j : {j : Fin 4 // j ≠ i},
    algebraMap K S (a j : K) * chartCoordinateGerm n a i p hp j ^ n = 0
  have h := congrArg (algebraMap A S) (chartRing_equation n a i)
  simpa only [map_add, map_sum, map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply K A S,
    chartStalkAlgebra_coordinate] using h

private theorem exists_chartCoordinate_not_mem (hn : 0 < n) :
    ∃ j : {j : Fin 4 // j ≠ i},
      surfaceChartCoordinate n a i j ∉ (chartPrime n a i p hp).asIdeal := by
  by_contra! h
  let P := (chartPrime n a i p hp).asIdeal
  have hs : (∑ j : {j : Fin 4 // j ≠ i},
      algebraMap K A (a j : K) * surfaceChartCoordinate n a i j ^ n) ∈ P := by
    apply P.sum_mem
    intro j _
    apply P.mul_mem_left
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let x := surfaceChartCoordinate n a i j
    change x ^ n ∈ P
    rw [congrArg (fun d : ℕ ↦ x ^ d) hm, pow_succ]
    exact P.mul_mem_left _ (h j)
  have hc : algebraMap K A (a i : K) ∈ P := by
    rw [eq_neg_of_add_eq_zero_left (chartRing_equation n a i)]
    exact P.neg_mem hs
  exact (chartPrime n a i p hp).isPrime.ne_top
    (P.eq_top_of_isUnit_mem hc ((a i).isUnit.map (algebraMap K A)))

private theorem chartCoordinateGerm_isUnit_iff (j : Fin 4) :
    IsUnit (chartCoordinateGerm n a i p hp j) ↔
      surfaceChartCoordinate n a i j ∉ (chartPrime n a i p hp).asIdeal := by
  let := chartStalkAlgebra n a i p hp
  let := chartStalkAlgebra_isLocalization n a i p hp
  rw [← chartStalkAlgebra_coordinate]
  exact IsLocalization.AtPrime.isUnit_to_map_iff
    («S» := S) (I := (chartPrime n a i p hp).asIdeal) _

/-- At least one non-normalized coordinate is a unit in the local ring, by the signed equation. -/
theorem exists_chartCoordinateGerm_isUnit (hn : 0 < n) :
    ∃ j : {j : Fin 4 // j ≠ i}, IsUnit (chartCoordinateGerm n a i p hp j) := by
  obtain ⟨j, hj⟩ := exists_chartCoordinate_not_mem n a i p hp hn
  exact ⟨j, (chartCoordinateGerm_isUnit_iff n a i p hp j).mpr hj⟩

/-- If the pivot coordinate is a unit, the two complementary coordinate differentials form
an ordered basis in the actual scheme stalk. -/
theorem exists_chartStalk_basis (hn : 0 < n) [CharZero K]
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = i)
    (hu : IsUnit (chartCoordinateGerm n a i p hp (σ 1))) :
    letI := (spOs (signedSurfaceToSpec n a) p).toAlgebra
    ∃ b : Module.Basis (Fin 2) S Ω[S⁄K], ∀ l,
      b l = KaehlerDifferential.D K S (chartCoordinateGerm n a i p hp (σ l.succ.succ)) := by
  subst i
  let := (spOs (signedSurfaceToSpec n a) p).toAlgebra
  let := chartStalkAlgebra n a (σ 0) p hp
  let := chartStalkAlgebra_tower n a (σ 0) p hp
  let := chartStalkAlgebra_isLocalization n a (σ 0) p hp
  have hj := (chartCoordinateGerm_isUnit_iff n a (σ 0) p hp _).mp hu
  obtain ⟨b, hb⟩ := exists_chartCoordinateBasis_atPrime n hn a σ
    (chartPrime n a (σ 0) p hp).asIdeal S hj
  exact ⟨b, fun l ↦ (hb l).trans (congrArg (KaehlerDifferential.D K S)
    (chartStalkAlgebra_coordinate n a (σ 0) p hp _))⟩

/-- In characteristic zero some non-normalized coordinate has unit affine partial derivative,
and its complementary coordinates give an ordered Kähler frame in the scheme stalk. -/
theorem exists_chartStalk_frame (hn : 0 < n) [CharZero K] :
    letI := (spOs (signedSurfaceToSpec n a) p).toAlgebra
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧
      IsUnit ((n : S) * spOs (signedSurfaceToSpec n a) p (a (σ 1) : K) *
        chartCoordinateGerm n a i p hp (σ 1) ^ (n - 1)) ∧
      ∃ b : Module.Basis (Fin 2) S Ω[S⁄K], ∀ l,
        b l = KaehlerDifferential.D K S (chartCoordinateGerm n a i p hp (σ l.succ.succ)) := by
  let := (spOs (signedSurfaceToSpec n a) p).toAlgebra
  obtain ⟨j, hu⟩ := exists_chartCoordinateGerm_isUnit n a i p hp hn
  let e := Equiv.swap (0 : Fin 4) i
  let σ := e.trans (Equiv.swap (e 1) j.val)
  have h0 : σ 0 = i := by
    change Equiv.swap (e 1) j.val (e 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by decide))
      (by simpa [e] using j.property.symm)]
    exact Equiv.swap_apply_left _ _
  have h1 : σ 1 = j.val := Equiv.swap_apply_left _ _
  have hu' : IsUnit (chartCoordinateGerm n a i p hp (σ 1)) := by rwa [h1]
  have hunit : IsUnit ((n : S) * spOs (signedSurfaceToSpec n a) p (a (σ 1) : K) *
      chartCoordinateGerm n a i p hp (σ 1) ^ (n - 1)) := by
    have hc : IsUnit ((n : K) * (a (σ 1) : K)) :=
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (a (σ 1)).ne_zero).isUnit
    simpa only [map_mul, map_natCast] using ((hc.map (spOs (signedSurfaceToSpec n a) p)).mul
      (hu'.pow (n - 1)))
  exact ⟨σ, h0, hunit, exists_chartStalk_basis n a i p hp hn σ h0 hu'⟩

end AbcDConjecture.Plane.Adjunction
