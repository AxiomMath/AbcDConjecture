/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Adjunction.ChartStalk
public import AbcDConjecture.Geometry.Plane.Adjunction.Transition
public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.Volume
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Geometry.Plane.Adjunction.GenericChart
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Transcendence.Geo.Ideal.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Smooth.RingCriterion
import AbcDConjecture.Vojta.Geometry.Logarithmic.Boundary
import AbcDConjecture.Vojta.Geometry.Logarithmic.BoundaryLine
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalFormula
import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.Tactic.FinCases

/-! # The local Poincaré residue in the signed affine charts

An ordering of the four ambient coordinates starts with the normalized coordinate and
then the coordinate eliminated by the Jacobian criterion. The complementary two
Kähler differentials give the local volume; the inverse partial derivative and the
orientation sign convert that volume to the residue used in the projective transition.
-/

public noncomputable section

open Matrix KaehlerDifferential
open scoped Matrix

namespace AbcDConjecture.Plane.Adjunction

variable {R : Type*} [CommRing R]

/-- The two coordinates complementary to the normalized coordinate and the Jacobian pivot. -/
def complementary (σ : Equiv.Perm (Fin 4)) (l : Fin 2) : Fin 4 := σ l.succ.succ

private theorem volume_pivot (σ : Equiv.Perm (Fin 4)) (x v w : Fin 4 → R)
    (hx : x (σ 0) = 1) (hv : v (σ 0) = 0) (hw : w (σ 0) = 0) :
    ((Equiv.Perm.sign σ : ℤ) : R) * volume x (Pi.single (σ 1) 1) v w =
      v (σ 2) * w (σ 3) - w (σ 2) * v (σ 3) := by
  classical
  let A : Matrix (Fin 4) (Fin 4) R := Matrix.of ![x, Pi.single (σ 1) 1, v, w]
  let B := A.submatrix id σ
  have hrow1 : ∀ l : Fin 4, B 1 l = if l = 1 then 1 else 0 := by
    intro l
    simp [A, B, Pi.single_apply]
  have hcol0 : ∀ l : Fin 4, B l 0 = if l = 0 then 1 else 0 := by
    intro l
    fin_cases l <;> simp [A, B, hx, hv, hw]
  rw [volume_eq_det]
  change ((Equiv.Perm.sign σ : ℤ) : R) * A.det = _
  rw [← Matrix.det_permute' σ A]
  change B.det = _
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, hcol0, Fin.succAbove_zero, ite_true, mul_one,
    show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ite_false, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_three, Matrix.submatrix_apply, hrow1, Fin.succAbove_zero,
    show (Fin.succ (0 : Fin 3)) = (1 : Fin 4) from rfl,
    show Fin.succ (1 : Fin 3) ≠ (1 : Fin 4) by decide,
    show Fin.succ (2 : Fin 3) ≠ (1 : Fin 4) by decide,
    ite_true, ite_false, mul_one, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_two]
  simp only [Fin.val_zero, pow_zero, one_mul]
  change v (σ 2) * w (σ 3) - v (σ 3) * w (σ 2) = _
  rw [mul_comm (v (σ 3)) (w (σ 2))]

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The projective residue equals the signed minor of the two complementary differentials
  divided by the nonzero affine partial derivative. The sign uses the full ordering `(i,j,l,m)`.
  In particular the expression is independent of the chosen nonzero Jacobian pivot. -/
theorem residueEval_eq_minor [CharZero k] (n : ℕ) (hn : 0 < n) (a : Fin 4 → kˣ)
    (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → F) (hi : x (σ 0) = 1)
    (hx : ∑ j, algebraMap k F (a j : k) * x j ^ n = 0)
    (D E : Derivation k F F) :
    let g := (n : F) * algebraMap k F (a (σ 1) : k) * x (σ 1) ^ (n - 1)
    g ≠ 0 → residueEval n a (σ 0) x D E =
      (((Equiv.Perm.sign σ : ℤ) : F) / g) *
        (D (x (σ 2)) * E (x (σ 3)) - E (x (σ 2)) * D (x (σ 3))) := by
  intro g hg
  let G (j : Fin 4) := (n : F) * algebraMap k F (a j : k) * x j ^ (n - 1)
  have hG : ∑ j, G j * x j = 0 := by
    have hs (j : Fin 4) : G j * x j = (n : F) * (algebraMap k F (a j : k) * x j ^ n) := by
      dsimp only [G]
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n from hn), mul_assoc]
    simp only [hs, ← Finset.mul_sum, hx, mul_zero]
  have hGi : G (σ 0) = (n : F) * algebraMap k F (a (σ 0) : k) := by simp [G, hi]
  have hni : (n : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact (_root_.map_ne_zero (algebraMap k F)).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hbi : (n : F) * algebraMap k F (a (σ 0) : k) ≠ 0 :=
    mul_ne_zero hni ((_root_.map_ne_zero (algebraMap k F)).mpr (Units.ne_zero _))
  have hu : IsUnit (G (σ 0)) := hGi ▸ hbi.isUnit
  have hswitch := volume_change_normal x (D ∘ x) (E ∘ x) G (σ 0) (σ 1) hu hG
    (normal_on_derivation n a x hx D) (normal_on_derivation n a x hx E)
  rw [hGi] at hswitch
  change _ = g * _ at hswitch
  have hminor := volume_pivot σ x (D ∘ x) (E ∘ x) hi
    (by simp [hi]) (by simp [hi])
  simp only [Function.comp_apply] at hminor
  have hsign : (((Equiv.Perm.sign σ : ℤ) : F)) ^ 2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_pow_two, Units.val_one,
      Int.cast_one]
  have hpivot : volume x (Pi.single (σ 1) 1) (D ∘ x) (E ∘ x) =
      ((Equiv.Perm.sign σ : ℤ) : F) *
        (D (x (σ 2)) * E (x (σ 3)) - E (x (σ 2)) * D (x (σ 3))) := by
    rw [← hminor, ← mul_assoc, ← pow_two, hsign, one_mul]
  rw [residueEval_eq_volume]
  rw [show _ / ((n : F) * algebraMap k F (a (σ 0) : k)) =
      volume x (Pi.single (σ 1) 1) (D ∘ x) (E ∘ x) / g from by
        apply (div_eq_div_iff hbi hg).mpr
        simpa only [mul_comm] using hswitch.symm]
  rw [hpivot, mul_div_right_comm]

/-- The minor is evaluation of the two Kähler differentials against the selected tangent
vectors, so the residue formula is intrinsic to the cotangent determinant line. -/
theorem residueEval_eq_differential_det [CharZero k] (n : ℕ) (hn : 0 < n) (a : Fin 4 → kˣ)
    (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → F) (hi : x (σ 0) = 1)
    (hx : ∑ j, algebraMap k F (a j : k) * x j ^ n = 0)
    (b : Module.Basis (Fin 2) F Ω[F⁄k]) :
    let g := (n : F) * algebraMap k F (a (σ 1) : k) * x (σ 1) ^ (n - 1)
    g ≠ 0 → residueEval n a (σ 0) x
      ((b.coord 0).compDer (KaehlerDifferential.D k F))
      ((b.coord 1).compDer (KaehlerDifferential.D k F)) =
        (((Equiv.Perm.sign σ : ℤ) : F) / g) *
          b.det (fun l ↦ KaehlerDifferential.D k F (x (complementary σ l))) := by
  intro g hg
  rw [residueEval_eq_minor n hn a σ x hi hx _ _ hg]
  congr 1
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [complementary, Module.Basis.toMatrix_apply, LinearMap.compDer, mul_comm]

section Scheme

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw atGen)
open AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData
  (stalk mem_support_iff_stalk_ne_top IsCartier)
open AbcDConjecture.RingHom (FormalChart)
open _root_.AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal)
open AbcDConjecture.Vojta.Geometry

variable {X : Scheme.{0}} [IsIntegral X] {k₀ : Type} [Field k₀] [CharZero k₀]
  {π : X ⟶ Spec (.of k₀)}

omit [IsIntegral X] [CharZero k₀] in
private theorem shift_to_units (h : SmoothN π 2) (p : X) (z : Fin 2 → X.presheaf.stalk p)
    (b : letI := (spOs π p).toAlgebra
         Module.Basis (Fin 2) (X.presheaf.stalk p) Ω[X.presheaf.stalk p⁄k₀])
    (hb : letI := (spOs π p).toAlgebra
          ∀ l, b l = KaehlerDifferential.D k₀ (X.presheaf.stalk p) (z l)) :
    ∃ w : Fin 2 → X.presheaf.stalk p, IsLogChart π ∅ p w ∧ (∀ l, IsUnit (w l)) ∧
      ∀ l, w l = z l ∨ w l = z l + 1 := by
  classical
  let := (spOs π p).toAlgebra
  let w (l : Fin 2) := if IsUnit (z l) then z l else z l + 1
  have hw (l : Fin 2) : IsUnit (w l) := by
    by_cases hzl : IsUnit (z l)
    · simp [w, hzl]
    · have hu := IsLocalRing.isUnit_or_isUnit_of_add_one
        (show (z l + 1) + -(z l) = 1 by simp)
      simpa [w, hzl] using hu.resolve_right (fun h' ↦ hzl (by simpa using h'.neg))
  have he (l : Fin 2) : w l = z l ∨ w l = z l + 1 := by
    by_cases hl : IsUnit (z l) <;> simp [w, hl]
  obtain ⟨y, hy⟩ := h.exists_chart p
  have hf : FormalChart (algebraMap k₀ (X.presheaf.stalk p)) y := (Sp.chart_iff.mp hy).2
  have hfw : FormalChart (algebraMap k₀ (X.presheaf.stalk p)) w := by
    apply AbcDConjecture.RingHom.FormalChart.of_basis hf.formallySmooth b
    intro l
    rw [hb l]
    rcases he l with hlo | hlo <;> simp [hlo]
  refine ⟨w, ⟨Sp.chart_iff.mpr ⟨hy.fpAt, hfw⟩, ?_⟩, hw, he⟩
  have htop : stalk (vanishingIdeal (Closeds.closure (∅ : Set X))) p = ⊤ := by
    have hp : p ∉ (vanishingIdeal (Closeds.closure (∅ : Set X))).support := by
      rw [mem_support_boundaryIdeal isClosed_empty]
      simp
    simpa only [mem_support_iff_stalk_ne_top, not_ne_iff] using hp
  rw [htop, eq_comm, Ideal.span_singleton_eq_top]
  exact Finset.prod_induction w IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one (fun l _ ↦ hw l)

/-- One basis and one nonzero calibration scalar describe the adjunction frame on every
normalized chart. A unit Jacobian pivot and a basis of complementary Kähler differentials
at the point give an actual regular unit frame of the native log canonical line, not merely
a nonzero rational differential. -/
theorem exists_local_residue_frames (h : SmoothN π 2) :
    letI := (spFn π).toAlgebra
    ∃ (b : Module.Basis (Fin 2) X.functionField Ω[X.functionField⁄k₀]) (c : X.functionField),
      c ≠ 0 ∧ ∀ (p : X) (n : ℕ) (_hn : 0 < n) (a : Fin 4 → k₀ˣ)
        (σ : Equiv.Perm (Fin 4)) (z : Fin 4 → X.presheaf.stalk p),
        let f := algebraMap (X.presheaf.stalk p) X.functionField
        let x := f ∘ z
        x (σ 0) = 1 → (∑ j, algebraMap k₀ X.functionField (a j : k₀) * x j ^ n = 0) →
        IsUnit ((n : X.presheaf.stalk p) * spOs π p (a (σ 1) : k₀) * z (σ 1) ^ (n - 1)) →
        (letI := (spOs π p).toAlgebra
          ∃ e : Module.Basis (Fin 2) (X.presheaf.stalk p) Ω[X.presheaf.stalk p⁄k₀],
            ∀ l, e l = KaehlerDifferential.D k₀ (X.presheaf.stalk p) (z (complementary σ l))) →
        ∃ u : (Raw X)ˣ, (logCanonical π (∅ : Set X)).RegAt p u.val ∧
          atGen X u.val = c * residueEval n a (σ 0) x
            ((b.coord 0).compDer (KaehlerDifferential.D k₀ X.functionField))
            ((b.coord 1).compDer (KaehlerDifferential.D k₀ X.functionField)) := by
  classical
  let := (spFn π).toAlgebra
  let : Smooth π := h.smooth
  let I := vanishingIdeal (Closeds.closure (∅ : Set X))
  have hI : IsCartier I := (snc_empty π).isCartier
  obtain ⟨b, c, hc, hb⟩ := h.genericVolume_det
  have hbd : atGen X (boundarySection (∅ : Set X)) ≠ 0 :=
    nonZeroDivisors.ne_zero ((cuts_boundary hI).regular hI (genericPoint X))
  refine ⟨b, c * atGen X (boundarySection (∅ : Set X)), mul_ne_zero hc.ne_zero hbd, ?_⟩
  intro p n hn a σ z f x hx he hunit hlocal
  obtain ⟨e, heBasis⟩ := hlocal
  obtain ⟨w, hw, hwUnit, hwEq⟩ := shift_to_units h p (z ∘ complementary σ) e heBasis
  obtain ⟨u, hu, hgen⟩ := h.frame_atGen hI hw
  let g := (n : X.presheaf.stalk p) * spOs π p (a (σ 1) : k₀) * z (σ 1) ^ (n - 1)
  let gF := (n : X.functionField) * algebraMap k₀ X.functionField (a (σ 1) : k₀) * x (σ 1) ^ (n - 1)
  have hgF : f g = gF := by
    dsimp only [g, gF, x, Function.comp_apply, f]
    rw [map_mul, map_mul, map_natCast, toFn_spOs, map_pow]
    rfl
  have hg : gF ≠ 0 := hgF ▸ (hunit.map f).ne_zero
  let s : X.presheaf.stalk p := ((Equiv.Perm.sign σ : ℤ) : X.presheaf.stalk p)
  have hs : IsUnit s := (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom _)
  have hwprod : IsUnit (∏ l, w l) :=
    Finset.prod_induction w IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one (fun l _ ↦ hwUnit l)
  obtain ⟨v, hv, hvGen⟩ := exists_raw_unit (X := X) (x := p)
    ((hwprod.mul hs).mul (hunit.unit⁻¹).isUnit)
  refine ⟨v * u, ?_, ?_⟩
  · exact hv.smul (M := (logCanonical π (∅ : Set X)).toMod) hu
  have hdf : (KaehlerDifferential.D k₀ X.functionField ∘ (f ∘ w)) =
      fun l ↦ KaehlerDifferential.D k₀ X.functionField (x (complementary σ l)) := by
    funext l
    rcases hwEq l with h | h <;> simp [h, x]
  rw [hb, hdf] at hgen
  change atGen X (v.val * u.val) = _
  rw [map_mul, hvGen, residueEval_eq_differential_det n hn a σ x hx he b hg]
  rw [map_mul, map_mul, map_prod, map_intCast]
  have hinv : f (↑(hunit.unit⁻¹) : X.presheaf.stalk p) = gF⁻¹ := by
    rw [← hgF]
    apply ((show IsUnit (f g) from hunit.map f).mul_eq_one_iff_eq_inv).mp
    rw [← map_mul]
    change f (↑(hunit.unit⁻¹) * g) = 1
    have hval : (↑hunit.unit : X.presheaf.stalk p) = g := hunit.unit_spec
    rw [← hval, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [hinv]
  change ((∏ l, f (w l)) * ((Equiv.Perm.sign σ : ℤ) : X.functionField) * gF⁻¹) * _ = _
  rw [div_eq_mul_inv]
  calc
    _ = (((Equiv.Perm.sign σ : ℤ) : X.functionField) * gF⁻¹) *
        ((∏ l, f (w l)) * atGen X u.val) := by ac_rfl
    _ = _ := by rw [hgen]; dsimp only [gF]; ac_rfl

end Scheme

section SignedSurface

open _root_.AlgebraicGeometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw atGen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (smoothAt)
open AbcDConjecture.Vojta.Geometry

variable {K : Type} [Field K] [CharZero K] (n : ℕ) (a : Fin 4 → Kˣ)

local notation "Surf" => signedSurface n a
local notation "πₛ" => signedSurfaceToSpec n a

/-- The regular affine coordinate ratios, evaluated in the local ring of a chart point. -/
abbrev chartGerm (i : Fin 4) (p : Surf) (hp : p ∈ chartOpen n a i) (j : Fin 4) :
    (Surf).presheaf.stalk p := chartCoordinateGerm n a i p hp j

/-- On each actual projective standard chart, at every point, the signed residue is the
  generic coefficient of a regular unit frame of the canonical line with empty boundary.
  The basis and normalization are chosen once for the whole surface. -/
theorem signedSurface_residue_frames (hn : 0 < n) [IsIntegral Surf] :
    letI := (spFn πₛ).toAlgebra
    ∃ (b : Module.Basis (Fin 2) (Surf).functionField Ω[(Surf).functionField⁄K])
      (c : (Surf).functionField), c ≠ 0 ∧ ∀ (i : Fin 4) (p : Surf) (hp : p ∈ chartOpen n a i),
        ∃ u : (Raw Surf)ˣ, (logCanonical πₛ (∅ : Set Surf)).RegAt p u.val ∧
          atGen Surf u.val = c * residueEval n a i
            (algebraMap ((Surf).presheaf.stalk p) (Surf).functionField ∘ chartGerm n a i p hp)
            ((b.coord 0).compDer (KaehlerDifferential.D K (Surf).functionField))
            ((b.coord 1).compDer (KaehlerDifferential.D K (Surf).functionField)) := by
  let := (spFn πₛ).toAlgebra
  let : Fact (0 < n) := ⟨hn⟩
  have hsm := surface_smooth n hn a
  let : Smooth πₛ := hsm.1
  have h₂ : SmoothN πₛ 2 := ⟨inferInstance, fun p ↦ by
    have h := (smoothAt πₛ p).rdim_eq_of_irreducible
    rw [hsm.2.2.2] at h
    exact_mod_cast h⟩
  obtain ⟨b, c, hc, hframe⟩ := exists_local_residue_frames h₂
  refine ⟨b, c, hc, fun i p hp ↦ ?_⟩
  obtain ⟨σ, hσ, hunit, hbasis⟩ := exists_chartStalk_frame n a i p hp hn
  let z := chartGerm n a i p hp
  let f := algebraMap ((Surf).presheaf.stalk p) (Surf).functionField
  have hx : f ∘ z = genericCoordinate n a i :=
    funext (algebraMap_chartCoordinateGerm n a i p hp)
  have hnorm : (f ∘ z) (σ 0) = 1 := by
    rw [hx, hσ, genericCoordinate_self]
  have hrel : ∑ j, algebraMap K (Surf).functionField (a j : K) * (f ∘ z) j ^ n = 0 := by
    rw [hx]
    exact genericCoordinate_equation n a i
  obtain ⟨u, hu, hgen⟩ := hframe p n hn a σ z hnorm hrel hunit hbasis
  exact ⟨u, hu, by simpa only [hσ] using hgen⟩

end SignedSurface

end AbcDConjecture.Plane.Adjunction
