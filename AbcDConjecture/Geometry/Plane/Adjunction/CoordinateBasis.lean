/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
import AbcDConjecture.Geometry.Plane.Smooth.Chart
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Extension.Generators
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! # Complementary coordinate differentials on a signed chart

On the locus where the chosen pivot coordinate is invertible, the differentials of the
remaining two coordinates form a basis, also after localizing at a point of that locus.
-/

public section

open AlgebraicGeometry KaehlerDifferential
open Algebra (PreSubmersivePresentation SubmersivePresentation)
open scoped KaehlerDifferential

namespace AbcDConjecture.Plane.Adjunction

variable {K : Type} [Field K]

/-- The coordinate `Xⱼ/Xᵢ` in the signed affine chart ring; for `j = i` it is one. -/
noncomputable def surfaceChartCoordinate (n : ℕ) (a : Fin 4 → Kˣ) (i j : Fin 4) :
    SurfaceChartRing n a i := by
  classical
  exact if h : j ≠ i then Ideal.Quotient.mk _ (MvPolynomial.X ⟨j, h⟩) else 1

/-- The normalizing coordinate of a chart is one. -/
@[simp] theorem surfaceChartCoordinate_self (n : ℕ) (a : Fin 4 → Kˣ) (i : Fin 4) :
    surfaceChartCoordinate n a i i = 1 := by
  simp [surfaceChartCoordinate]

/-- A non-normalized coordinate is the class of the corresponding affine variable. -/
theorem surfaceChartCoordinate_of_ne (n : ℕ) (a : Fin 4 → Kˣ) {i j : Fin 4} (h : j ≠ i) :
    surfaceChartCoordinate n a i j = Ideal.Quotient.mk _ (MvPolynomial.X ⟨j, h⟩) := by
  unfold surfaceChartCoordinate
  rw [dite_eq_left h]

private theorem succ_succ_of_ne_zero_one (r : Fin 4) (h0 : r ≠ 0) (h1 : r ≠ 1) :
    ∃ l : Fin 2, l.succ.succ = r := by
  rcases r.eq_zero_or_eq_succ with rfl | ⟨s, rfl⟩
  · exact (h0 rfl).elim
  rcases s.eq_zero_or_eq_succ with rfl | ⟨l, rfl⟩
  · exact (h1 rfl).elim
  · exact ⟨l, rfl⟩

private theorem right_range_isCompl (σ : Equiv.Perm (Fin 4))
    (j : {k : Fin 4 // k ≠ σ 0}) (hj : j.val = σ 1)
    (f : Fin 2 → {k : Fin 4 // k ≠ σ 0}) (hf : ∀ l, (f l).val = σ l.succ.succ) :
    IsCompl (Set.range (Sum.inr ∘ f : Fin 2 → Unit ⊕ {k : Fin 4 // k ≠ σ 0}))
      (Set.range (Sum.elim (fun _ : Unit ↦ Sum.inl ()) (fun _ : Unit ↦ Sum.inr j))) := by
  let g : Unit ⊕ Unit → Unit ⊕ {k : Fin 4 // k ≠ σ 0} :=
    Sum.elim (fun _ ↦ Sum.inl ()) (fun _ ↦ Sum.inr j)
  change IsCompl _ (Set.range g)
  suffices h : Set.range (Sum.inr ∘ f : Fin 2 → Unit ⊕ {k : Fin 4 // k ≠ σ 0}) =
      (Set.range g)ᶜ by
    rw [h]
    exact isCompl_compl.symm
  ext r
  rw [Set.mem_compl_iff]
  cases r with
  | inl u =>
    constructor
    · rintro ⟨l, hl⟩
      cases hl
    · intro hr
      cases u
      exact (hr ⟨Sum.inl (), rfl⟩).elim
  | inr k =>
    have hmem : Sum.inr k ∈ Set.range g ↔ k = j := by
      constructor
      · rintro ⟨u | u, hu⟩
        · cases hu
        · exact (Sum.inr.inj hu).symm
      · rintro rfl
        exact ⟨Sum.inr (), rfl⟩
    rw [hmem]
    constructor
    · rintro ⟨l, hl⟩ rfl
      have hh := congrArg Subtype.val (Sum.inr.inj hl)
      rw [hf, hj] at hh
      exact Fin.succ_succ_ne_one l (σ.injective hh)
    · intro hk
      obtain ⟨r, hr⟩ := σ.surjective k.val
      have h0 : r ≠ 0 := fun h ↦ k.property (by simpa [h] using hr.symm)
      have h1 : r ≠ 1 := fun h ↦ hk (Subtype.ext (by simpa [hj, h] using hr.symm))
      obtain ⟨l, rfl⟩ := succ_succ_of_ne_zero_one r h0 h1
      exact ⟨l, congrArg Sum.inr (Subtype.ext ((hf l).trans hr))⟩

variable [CharZero K]

/-- After inverting the pivot indexed by `σ 1` on the chart `σ 0`, the other two
coordinate differentials form the ordered basis of Kähler differentials. -/
theorem exists_chartCoordinateBasis_away (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ)
    (σ : Equiv.Perm (Fin 4)) :
    let A := SurfaceChartRing n a (σ 0)
    let R := Localization.Away (surfaceChartCoordinate n a (σ 0) (σ 1))
    ∃ b : Module.Basis (Fin 2) R Ω[R⁄K], ∀ l,
      b l = D K R (algebraMap A R (surfaceChartCoordinate n a (σ 0) (σ l.succ.succ))) := by
  dsimp only
  let A := SurfaceChartRing n a (σ 0)
  let x : A := surfaceChartCoordinate n a (σ 0) (σ 1)
  let B := Localization.Away x
  let I := {k : Fin 4 // k ≠ σ 0}
  let j : I := ⟨σ 1, σ.injective.ne (by decide)⟩
  let f (l : Fin 2) : I := ⟨σ l.succ.succ, σ.injective.ne (Fin.succ_ne_zero _)⟩
  let P := chartPre n a (σ 0) j
  let Q := PreSubmersivePresentation.localizationAway B x
  have hx : IsUnit (algebraMap A B x) := IsLocalization.Away.algebraMap_isUnit x
  have hJac : IsUnit (Q.comp P).jacobian := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def]
    rw [show Q.jacobian = algebraMap A B x from
      PreSubmersivePresentation.localizationAway_jacobian x]
    have hcoeff : IsUnit (algebraMap K A ((a (σ 1) : K) * n)) :=
      (isUnit_iff_ne_zero.mpr (mul_ne_zero (a (σ 1)).ne_zero (Nat.cast_ne_zero.mpr hn.ne'))).map _
    rw [show P.jacobian = algebraMap K A ((a (σ 1) : K) * n) * x ^ (n - 1) from by
      dsimp only [P, x]
      rw [chartPre_jacobian, surfaceChartCoordinate_of_ne n a j.property]]
    rw [map_mul, map_pow]
    exact ((hcoeff.map (algebraMap A B)).mul (hx.pow _)).mul hx
  let S : SubmersivePresentation K B (Unit ⊕ I) (Unit ⊕ Unit) := ⟨Q.comp P, hJac⟩
  have hf : Function.Injective (Sum.inr ∘ f : Fin 2 → Unit ⊕ I) := by
    intro l m h
    exact Fin.succ_injective _ (Fin.succ_injective _ (σ.injective
      (congrArg Subtype.val (Sum.inr.inj h))))
  have hcomp : IsCompl (Set.range (Sum.inr ∘ f : Fin 2 → Unit ⊕ I)) (Set.range S.map) := by
    have hs : S.map = Sum.elim (fun _ : Unit ↦ Sum.inl ()) (fun _ : Unit ↦ Sum.inr j) := by
      funext u
      cases u <;> simp [S, Q, P]
    rw [hs]
    exact right_range_isCompl σ j rfl f (fun _ ↦ rfl)
  refine ⟨S.basisKaehlerOfIsCompl hf hcomp, fun l ↦ ?_⟩
  rw [SubmersivePresentation.basisKaehlerOfIsCompl_apply]
  have hval : S.val (Sum.inr (f l)) = algebraMap A B (P.val (f l)) := by
    change (Q.comp P).toGenerators.val (Sum.inr (f l)) = _
    rw [PreSubmersivePresentation.toGenerators_comp, Algebra.Generators.comp_val]
    rfl
  change D K B (S.val (Sum.inr (f l))) = _
  rw [hval, show P.val (f l) = Ideal.Quotient.mk _ (MvPolynomial.X (f l)) from
    chartPre_val n a (σ 0) j (f l), surfaceChartCoordinate_of_ne n a (f l).property]

/-- The complementary basis persists in any localization whose denominators include the pivot. -/
theorem exists_chartCoordinateBasis_of_isLocalization (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ)
    (σ : Equiv.Perm (Fin 4))
    (M : Submonoid (SurfaceChartRing n a (σ 0))) (R : Type*) [CommRing R]
    [Algebra (SurfaceChartRing n a (σ 0)) R] [IsLocalization M R] [Algebra K R]
    [IsScalarTower K (SurfaceChartRing n a (σ 0)) R]
    (hj : surfaceChartCoordinate n a (σ 0) (σ 1) ∈ M) :
    ∃ b : Module.Basis (Fin 2) R Ω[R⁄K], ∀ l,
      b l = D K R (algebraMap (SurfaceChartRing n a (σ 0)) R
        (surfaceChartCoordinate n a (σ 0) (σ l.succ.succ))) := by
  let A := SurfaceChartRing n a (σ 0)
  let x : A := surfaceChartCoordinate n a (σ 0) (σ 1)
  let B := Localization.Away x
  have hle : Submonoid.powers x ≤ M := Submonoid.powers_le.mpr hj
  let : Algebra B R := IsLocalization.localizationAlgebraOfSubmonoidLe B R _ M hle
  let : IsScalarTower A B R := IsLocalization.localization_isScalarTower_of_submonoid_le B R _ M hle
  let : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K A B, ← IsScalarTower.algebraMap_apply A B R,
      ← IsScalarTower.algebraMap_apply K A R]
  let : IsLocalization (M.map (algebraMap A B)) R :=
    IsLocalization.isLocalization_of_submonoid_le B R _ M hle
  let : Algebra.FormallyEtale B R :=
    Algebra.FormallyEtale.of_isLocalization (M.map (algebraMap A B))
  obtain ⟨b, hb⟩ := exists_chartCoordinateBasis_away n hn a σ
  refine ⟨(b.baseChange R).map (tensorKaehlerEquivOfFormallyEtale K B R), fun l ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D,
    ← IsScalarTower.algebraMap_apply A B R]

/-- The complementary basis at a chart point. The prime-localization hypothesis allows `R`
to be either `Localization.AtPrime p` or a chart stalk with its localization structure. -/
theorem exists_chartCoordinateBasis_atPrime (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ)
    (σ : Equiv.Perm (Fin 4)) (p : Ideal (SurfaceChartRing n a (σ 0))) [p.IsPrime]
    (R : Type*) [CommRing R] [Algebra (SurfaceChartRing n a (σ 0)) R]
    [IsLocalization.AtPrime R p] [Algebra K R] [IsScalarTower K (SurfaceChartRing n a (σ 0)) R]
    (hj : surfaceChartCoordinate n a (σ 0) (σ 1) ∉ p) :
    ∃ b : Module.Basis (Fin 2) R Ω[R⁄K], ∀ l,
      b l = D K R (algebraMap (SurfaceChartRing n a (σ 0)) R
        (surfaceChartCoordinate n a (σ 0) (σ l.succ.succ))) :=
  exists_chartCoordinateBasis_of_isLocalization n hn a σ p.primeCompl R hj

end AbcDConjecture.Plane.Adjunction
