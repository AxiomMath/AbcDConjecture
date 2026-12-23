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
public import AbcDConjecture.Vojta.Statements
public import Mathlib.LinearAlgebra.Projectivization.Basic
import AbcDConjecture.Geometry.Plane.ChartBaseChange
import AbcDConjecture.Geometry.Plane.ChartPoints
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs

/-! # Charts, scalar extension, and homogeneous coordinates on the signed surface -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped BigOperators

namespace AbcDConjecture.Plane

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

open HomogeneousLocalization

section ChartRing

variable {K : Type} [Field K] (n : ℕ) (a : Fin 4 → Kˣ) (i : Fin 4)

local notation "A" => projectiveGrading K
local notation "B" => signedSurfaceGrading n a
local notation "q" => signedSurfaceQuotient n a
local notation "x" => coordClass n a i
local notation "H" => Away B x
local notation "R" => signedSurfaceRing n a
local notation "S" => Localization.Away x
local notation "T" => SurfaceChartRing n a i
local notation "P" => MvPolynomial {j : Fin 4 // j ≠ i} K
local notation "ε" => (algebraMap H S)
local notation "l" => (algebraMap R S)

/-- Substitute one for the distinguished projective coordinate. -/
def chartDehom : MvPolynomial (Fin 4) K →ₐ[K] P :=
  aeval fun j ↦ if h : j = i then 1 else X ⟨j, h⟩

private theorem chartDehom_C (b : K) : chartDehom i (C b) = C b := aeval_C _ _

private theorem chartDehom_X_self : chartDehom (K := K) i (X i) = 1 := by
  simp [chartDehom]

private theorem chartDehom_X_ne (j : {j : Fin 4 // j ≠ i}) :
    chartDehom (K := K) i (X j.val) = X j := by
  simp [chartDehom, j.property]

/-- The homogeneous signed equation after setting `X i = 1`. -/
theorem chartDehom_signedPolynomial :
    chartDehom i (signedPolynomial n a) =
      C (a i : K) + ∑ j : {j : Fin 4 // j ≠ i}, C (a j : K) * X j ^ n := by
  rw [signedPolynomial, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [map_mul, map_pow, chartDehom_C, chartDehom_X_self, one_pow, mul_one]
  congr 1
  rw [Finset.sum_subtype (p := fun j : Fin 4 ↦ j ≠ i) _ (fun j ↦ by simp)
    (fun j ↦ C (a j : K) * chartDehom i (X j) ^ n)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [chartDehom_X_ne]

private def evalChartQuot : MvPolynomial (Fin 4) K →+* T :=
  (Ideal.Quotient.mk _).comp (chartDehom i).toRingHom

private def evalSurfaceQuot : R →+* T :=
  Ideal.Quotient.lift _ (evalChartQuot n a i) <| by
    intro p hp
    have h : signedSurfaceIdeal n a ≤ RingHom.ker (evalChartQuot n a i) := by
      rw [signedSurfaceIdeal, Ideal.span_le]
      intro f hf
      obtain rfl : f = signedPolynomial n a := hf
      change Ideal.Quotient.mk _ (chartDehom i (signedPolynomial n a)) = 0
      rw [chartDehom_signedPolynomial]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact h hp

private theorem evalSurfaceQuot_X : evalSurfaceQuot n a i x = 1 := by
  change Ideal.Quotient.mk _ (chartDehom i (X i)) = 1
  rw [chartDehom_X_self, map_one]

private def dehomRingHom : H →+* T :=
  (Localization.awayLift (evalSurfaceQuot n a i) x
      (isUnit_iff_exists_inv.mpr ⟨1, by rw [evalSurfaceQuot_X, mul_one]⟩)).comp ε

private theorem dehomRingHom_mk (d : ℕ) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    dehomRingHom n a i (Away.mk B (coordClass_mem i) d (q p)
      (by rw [Nat.nsmul_eq_mul, mul_one]; exact GradedRingHom.map_mem q hp)) =
      Ideal.Quotient.mk _ (chartDehom i p) := by
  simp only [dehomRingHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  rw [Localization.awayLift_mk (evalSurfaceQuot n a i) x (q p) 1
    (by rw [evalSurfaceQuot_X, mul_one]), one_pow, mul_one]
  rfl

/-- The coefficient map to the homogeneous localization, via the degree-zero piece. -/
def chartCoeff : K →+* H :=
  (fromZeroRingHom B (Submonoid.powers x)).comp
    ((GradedRingHom.gradedZeroRingHom q).comp (algebraMap K (A 0)))

private theorem chartCoeff_eq_mk (b : K) : chartCoeff n a i b =
    Away.mk B (coordClass_mem i) 0 (q (C b))
      (by rw [zero_smul]; exact GradedRingHom.map_mem q (isHomogeneous_C _ _)) := by
  apply val_injective (Submonoid.powers x)
  rw [Away.val_mk]
  change Localization.mk (q (C b)) (1 : Submonoid.powers x) = Localization.mk _ _
  exact congrArg (Localization.mk (q (C b))) (Subtype.ext (pow_zero x).symm)

private def ratioEval : MvPolynomial (Fin 4) K →+* H :=
  eval₂Hom (chartCoeff n a i) (chartRatio n a i)

private def affineEval : P →+* H :=
  eval₂Hom (chartCoeff n a i) fun j ↦ chartRatio n a i j

private theorem chartRatio_self : chartRatio n a i i = 1 := by
  apply val_injective (Submonoid.powers x)
  simp [chartRatio_eq_mk]

private theorem affineEval_dehom (p : MvPolynomial (Fin 4) K) :
    affineEval n a i (chartDehom i p) = ratioEval n a i p := by
  apply MvPolynomial.hom_eq_hom ((affineEval n a i).comp (chartDehom i).toRingHom)
    (ratioEval n a i) _ _ p
  · ext b
    simp [affineEval, chartDehom, ratioEval]
  · intro j
    by_cases h : j = i
    · subst j
      simp [chartDehom_X_self, ratioEval, chartRatio_self]
    · simpa [ratioEval, affineEval] using
        congrArg (affineEval n a i) (chartDehom_X_ne (K := K) i (⟨j, h⟩ : {j // j ≠ i}))

private theorem eval₂_mul_coord {U : Type*} [CommSemiring U] {p : MvPolynomial (Fin 4) K}
    {d : ℕ} (hp : p.IsHomogeneous d) (f : K →+* U) (v : Fin 4 → U) (c : U) :
    p.eval₂ f v * c ^ d = p.eval₂ f (fun j ↦ v j * c) := by
  rw [eval₂_eq, eval₂_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_apply, mul_assoc]
  have hm' : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hm)
  rw [hm']

private theorem chartRatio_mul (j : Fin 4) : (chartRatio n a i j).val * l x =
    l (coordClass n a j) := by
  simpa only [chartRatio_eq_mk, Away.val_mk, pow_one, Localization.mk_eq_mk'] using
    (IsLocalization.mk'_spec S (coordClass n a j) (⟨x, ⟨1, pow_one _⟩⟩ : Submonoid.powers x))

private theorem ratioEval_mul_pow (p : MvPolynomial (Fin 4) K) {d : ℕ} (hp : p.IsHomogeneous d) :
    (ratioEval n a i p).val * l x ^ d = l (q p) := by
  let f : MvPolynomial (Fin 4) K →+* S := RingHom.comp l (GradedRingHom.toRingHom q)
  let g : K →+* S := f.comp MvPolynomial.C
  have hg : RingHom.comp ε (chartCoeff n a i) = g := by
    ext b
    change Localization.mk (q (C b)) 1 = l (q (C b))
    rw [Localization.mk_one_eq_algebraMap]
  have h₁ : RingHom.comp ε (ratioEval n a i) =
      eval₂Hom g (fun j ↦ (chartRatio n a i j).val) := by
    apply RingHom.ext
    exact MvPolynomial.hom_eq_hom _ _
      (by ext b; simpa [ratioEval] using DFunLike.congr_fun hg b) (by simp [ratioEval])
  have h₂ : eval₂Hom g (fun j ↦ (chartRatio n a i j).val * l x) = f := by
    apply RingHom.ext
    exact MvPolynomial.hom_eq_hom _ _ (by ext b; simp [g])
      (fun j ↦ by simpa [f] using chartRatio_mul n a i j)
  change (RingHom.comp ε (ratioEval n a i) p) * l x ^ d = f p
  rw [h₁, ← h₂]
  exact eval₂_mul_coord hp g _ _

private theorem ratioEval_eq_mk (p : MvPolynomial (Fin 4) K) {d : ℕ} (hp : p.IsHomogeneous d) :
    ratioEval n a i p = Away.mk B (coordClass_mem i) d (q p)
      (by rw [Nat.nsmul_eq_mul, mul_one]; exact GradedRingHom.map_mem q hp) := by
  apply val_injective (Submonoid.powers x)
  have hu : IsUnit (l x) := IsLocalization.Away.algebraMap_isUnit x
  apply (hu.pow d).mul_left_inj.mp
  rw [ratioEval_mul_pow n a i p hp, Away.val_mk, Localization.mk_eq_mk']
  simpa only [map_pow] using
    (IsLocalization.mk'_spec S (q p) (⟨x ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers x)).symm

private def homogenRingHom : T →+* H :=
  Ideal.Quotient.lift _ (affineEval n a i) <| by
    intro p hp
    have h : Ideal.span {C (a i : K) + ∑ j : {j : Fin 4 // j ≠ i}, C (a j : K) * X j ^ n} ≤
        RingHom.ker (affineEval n a i) := by
      rw [Ideal.span_le]
      intro f hf
      obtain rfl : f = _ := hf
      change affineEval n a i _ = 0
      rw [← chartDehom_signedPolynomial n a i, affineEval_dehom, ratioEval_eq_mk _ _ _ _
        (signedPolynomial_mem n a)]
      have hz : q (signedPolynomial n a) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      apply val_injective (Submonoid.powers x)
      simp [Away.val_mk, hz, Localization.mk_zero]
    exact h hp

private theorem homogenRingHom_right_inv : Function.RightInverse (homogenRingHom n a i)
    (dehomRingHom n a i) := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  change (dehomRingHom n a i).comp (affineEval n a i) p = Ideal.Quotient.mk _ p
  apply MvPolynomial.hom_eq_hom _ _ _ _ p
  · ext b
    simp only [RingHom.comp_apply, affineEval, eval₂Hom_C, chartCoeff_eq_mk,
      dehomRingHom_mk _ _ _ 0 (C b) (isHomogeneous_C _ _), chartDehom_C]
  · intro j
    have h := dehomRingHom_mk n a i 1 (X j.val) (isHomogeneous_X _ _)
    simpa [affineEval, chartRatio_eq_mk, chartDehom_X_ne] using h

private theorem homogenRingHom_left_inv : Function.LeftInverse (homogenRingHom n a i)
    (dehomRingHom n a i) := by
  intro z
  obtain ⟨d, r, hr, rfl⟩ := Away.mk_surjective B (coordClass_mem i) z
  have hr' : ∃ p ∈ A (d • (1 : ℕ)), q p = r := hr
  obtain ⟨p, hp, rfl⟩ := hr'
  have hh : p ∈ A d := by simpa only [Nat.nsmul_eq_mul, mul_one] using hp
  have h : p.IsHomogeneous d := hh
  rw [dehomRingHom_mk n a i d p h]
  change affineEval n a i (chartDehom i p) = _
  rw [affineEval_dehom, ratioEval_eq_mk n a i p h]

/-- The standard chart of the signed surface, with coordinates given by the projective ratios. -/
def canonicalChart : ChartPresentation n a i where
  equiv := { dehomRingHom n a i with
    invFun := homogenRingHom n a i
    left_inv := homogenRingHom_left_inv n a i
    right_inv := homogenRingHom_right_inv n a i }
  ratio j := by
    change dehomRingHom n a i (chartRatio n a i j) = _
    have h := dehomRingHom_mk n a i 1 (X j.val) (isHomogeneous_X _ _)
    simpa [chartRatio_eq_mk, chartDehom_X_ne] using h

/-- Dehomogenizing a homogeneous fraction sets the distinguished coordinate to one. -/
theorem canonicalChart_mk (d : ℕ) (p : MvPolynomial (Fin 4) K) (hp : p.IsHomogeneous d) :
    (canonicalChart n a i).equiv (Away.mk B (coordClass_mem i) d (q p)
      (by rw [Nat.nsmul_eq_mul, mul_one]; exact GradedRingHom.map_mem q hp)) =
      Ideal.Quotient.mk _ (chartDehom i p) :=
  dehomRingHom_mk n a i d p hp

/-- Dehomogenization respects the coefficient map. -/
theorem canonicalChart_coeff (b : K) :
    (canonicalChart n a i).equiv (chartCoeff n a i b) = algebraMap K T b := by
  rw [chartCoeff_eq_mk, canonicalChart_mk n a i 0 (C b) (isHomogeneous_C _ _), chartDehom_C]
  rfl

private theorem coefficient_map_away (b : K) :
    Away.map q (X i) (fromZeroRingHom A (Submonoid.powers (X i)) (algebraMap K (A 0) b)) =
      chartCoeff n a i b := by
  let c : A 0 := algebraMap K (A 0) b
  change Away.map q (X i) (HomogeneousLocalization.mk ⟨0, c, 1, Submonoid.one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, GradedRingHom.gradedZeroRingHom q c, 1, Submonoid.one_mem _⟩
  rw [Away.map, HomogeneousLocalization.map_mk]
  apply val_injective (Submonoid.powers x)
  change Localization.mk (q c) (⟨q 1, _⟩ : Submonoid.powers x) = Localization.mk (q c) 1
  exact congrArg (Localization.mk (q c)) (Subtype.ext (map_one q))

/-- The canonical chart inclusion lies over the scalar map from the base field. -/
theorem canonicalChart_toSpec :
    (canonicalChart n a i).ι ≫ signedSurfaceToSpec n a = Spec.algebraMap K T := by
  let dehom : H →+* T := (canonicalChart n a i).equiv.toRingHom
  let awayQuot : Away A (X i) →+* H := Away.map q (X i)
  let fromZero : A 0 →+* Away A (X i) := fromZeroRingHom A (Submonoid.powers (X i))
  have hcoeff : dehom.comp (awayQuot.comp (fromZero.comp (algebraMap K (A 0)))) =
      algebraMap K T := by
    apply RingHom.ext
    intro b
    change (canonicalChart n a i).equiv (Away.map q (X i)
      (fromZeroRingHom A (Submonoid.powers (X i)) (algebraMap K (A 0) b))) = algebraMap K T b
    rw [coefficient_map_away, canonicalChart_coeff]
  change (Spec.map (CommRingCat.ofHom dehom) ≫ Proj.awayι B x (coordClass_mem i) (by decide)) ≫
    (Proj.map q (signedSurface_irrelevant_le_map n a) ≫
      (Proj.toSpecZero A ≫ Spec.algebraMap K (A 0))) = _
  rw [Category.assoc, Proj.awayι_comp_map_assoc q (signedSurface_irrelevant_le_map n a)
    (by decide : 0 < (1 : ℕ)) (X i) (isHomogeneous_X K i),
    Proj.awayι_toSpecZero_assoc A (X i) (isHomogeneous_X K i) (by decide)]
  change Spec.map (CommRingCat.ofHom dehom) ≫ Spec.map (CommRingCat.ofHom awayQuot) ≫
    Spec.map (CommRingCat.ofHom fromZero) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (A 0))) =
      Spec.map (CommRingCat.ofHom (algebraMap K T))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcoeff]

end ChartRing

/-- The affine equations, Cartesian base change and field-valued projective point
correspondence of the signed surface, with the test for homogeneous zero loci. -/
theorem surface_charts {K : Type} [Field K]
    (n : ℕ) (hn : 0 < n) (a : Fin 4 → Kˣ) :
    ∃ charts : ∀ i, ChartPresentation n a i,
      (∀ i, (charts i).ι ≫ signedSurfaceToSpec n a = Spec.algebraMap K (SurfaceChartRing n a i)) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
      let a' := fun i ↦ Units.map (algebraMap K L).toMonoidHom (a i)
      (∃ g : signedSurface n a' ⟶ signedSurface n a,
        IsPullback g (signedSurfaceToSpec n a') (signedSurfaceToSpec n a) (Spec.algebraMap K L) ∧
        (∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
          g ⁻¹' surfaceZeroLocus n a f = surfaceZeroLocus n a' (f.map (algebraMap K L))) ∧
        ∀ i, ∃ (cL : ChartPresentation n a' i)
            (φ : SurfaceChartRing n a i →+* SurfaceChartRing n a' i),
          (∀ j, φ (Ideal.Quotient.mk _ (X j)) = Ideal.Quotient.mk _ (X j)) ∧
          (∀ b : K, φ (algebraMap K _ b) = algebraMap L _ (algebraMap K L b)) ∧
          cL.ι ≫ g = Spec.map (CommRingCat.ofHom φ) ≫ (charts i).ι) ∧
      ∃ e : Vojta.Pt (signedSurfaceToSpec n a) L ≃
        {p : Projectivization L (Fin 4 → L) // ∃ (v : Fin 4 → L) (hv : v ≠ 0),
          Projectivization.mk L v hv = p ∧ ∑ i, algebraMap K L (a i : K) * v i ^ n = 0},
        ∀ (P : Vojta.Pt (signedSurfaceToSpec n a) L) (v : Fin 4 → L) (hv : v ≠ 0),
          Projectivization.mk L v hv = (e P).val →
          (∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
            (Set.range P.val ⊆ surfaceZeroLocus n a f ↔ aeval v f = 0)) ∧
          ∀ i, v i ≠ 0 → ∃ h : SurfaceChartRing n a i →ₐ[K] L,
            (∀ j, h (Ideal.Quotient.mk _ (X j)) = v j / v i) ∧
              P.val = Spec.map (CommRingCat.ofHom h.toRingHom) ≫ (charts i).ι := by
  -- The chart construction and point correspondence do not require positivity of the degree.
  have _ := hn
  refine ⟨canonicalChart n a, canonicalChart_toSpec n a, ?_⟩
  intro L _ _
  dsimp only
  exact ⟨surface_charts_baseChange n a (canonicalChart n a) (canonicalChart_toSpec n a)
    (canonicalChart n _) (canonicalChart_toSpec n _),
    surface_charts_points (canonicalChart n a) (canonicalChart_toSpec n a)⟩

end

end AbcDConjecture.Plane
