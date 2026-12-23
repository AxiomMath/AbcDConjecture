/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Model
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Defs

/-! # Affine dehomogenization of the diagonal plane curve -/

public section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace AbcDConjecture.Remarks.Fermat

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coordinate ring obtained by setting one of the three coordinates to one. -/
abbrev DiagonalChartRing {K : Type*} [Field K] (n : ℕ) (a : Fin 3 → Kˣ) (i : Fin 3) :=
  MvPolynomial {j : Fin 3 // j ≠ i} K ⧸ Ideal.span
    {C (a i : K) + ∑ j : {j : Fin 3 // j ≠ i}, C (a j : K) * X j ^ n}

section ChartDefs

variable {K : Type*} [Field K] {n : ℕ} {a : Fin 3 → Kˣ}

/-- The degree-one coordinate in the homogeneous quotient. -/
abbrev diagonalCoordClass (n : ℕ) (a : Fin 3 → Kˣ) (i : Fin 3) := diagonalQuotient n a (X i)

/-- The class of a coordinate still has degree one. -/
theorem diagonalCoordClass_mem (i : Fin 3) : diagonalCoordClass n a i ∈ diagonalGrading n a 1 :=
  (diagonalQuotient n a).map_mem (MvPolynomial.isHomogeneous_X K i)

/-- The affine generator on the `i`-chart is the fraction `X_j / X_i`. -/
def diagonalChartRatio (n : ℕ) (a : Fin 3 → Kˣ) (i j : Fin 3) :
    HomogeneousLocalization.Away (diagonalGrading n a) (diagonalCoordClass n a i) :=
  HomogeneousLocalization.Away.mk _ (diagonalCoordClass_mem i) 1 (diagonalCoordClass n a j)
    (by simpa using diagonalCoordClass_mem (n := n) (a := a) j)

/-- The chosen coordinate ratio as a homogeneous fraction. -/
theorem diagonalChartRatio_eq_mk (n : ℕ) (a : Fin 3 → Kˣ) (i j : Fin 3) :
    diagonalChartRatio n a i j =
      HomogeneousLocalization.Away.mk _ (diagonalCoordClass_mem i) 1 (diagonalCoordClass n a j)
      (by simpa using diagonalCoordClass_mem (n := n) (a := a) j) := by
  unfold diagonalChartRatio
  rfl

/-- Presentation of the canonical affine chart with the ratios as distinguished generators. -/
structure DiagonalChartPresentation (n : ℕ) (a : Fin 3 → Kˣ) (i : Fin 3) where
  /-- Dehomogenization of the degree-zero localization. -/
  equiv : HomogeneousLocalization.Away (diagonalGrading n a) (diagonalCoordClass n a i) ≃+*
    DiagonalChartRing n a i
  /-- Images of the fractions specifying the chart coordinates. -/
  ratio (j : {j : Fin 3 // j ≠ i}) : equiv (diagonalChartRatio n a i j) = Ideal.Quotient.mk _ (X j)

/-- Inclusion of the affine scheme in the projective hypersurface using its chart presentation. -/
@[expose] def DiagonalChartPresentation.ι {i : Fin 3} (C : DiagonalChartPresentation n a i) :
    Spec (.of (DiagonalChartRing n a i)) ⟶ diagonalCurve n a :=
  Spec.map (CommRingCat.ofHom C.equiv.toRingHom) ≫
    Proj.awayι _ _ (diagonalCoordClass_mem i) Nat.one_pos

end ChartDefs

section ChartRing

variable {K : Type*} [Field K] (n : ℕ) (a : Fin 3 → Kˣ) (i : Fin 3)

local notation "A" => homogeneousSubmodule (Fin 3) K
local notation "B" => diagonalGrading n a
local notation "q" => diagonalQuotient n a
local notation "x" => diagonalCoordClass n a i
local notation "H" => Away B x
local notation "R" => diagonalRing n a
local notation "S" => Localization.Away x
local notation "T" => DiagonalChartRing n a i
local notation "P" => MvPolynomial {j : Fin 3 // j ≠ i} K
local notation "ε" => (algebraMap H S)
local notation "l" => (algebraMap R S)

/-- Substitute one for the distinguished projective coordinate. -/
def diagonalChartDehom : MvPolynomial (Fin 3) K →ₐ[K] P :=
  aeval fun j ↦ if h : j = i then 1 else X ⟨j, h⟩

private theorem diagonalChartDehom_C (b : K) : diagonalChartDehom i (C b) = C b := aeval_C _ _

private theorem diagonalChartDehom_X_self : diagonalChartDehom (K := K) i (X i) = 1 := by
  simp [diagonalChartDehom]

private theorem diagonalChartDehom_X_ne (j : {j : Fin 3 // j ≠ i}) :
    diagonalChartDehom (K := K) i (X j.val) = X j := by
  simp [diagonalChartDehom, j.property]

/-- The homogeneous diagonal equation after setting `X i = 1`. -/
theorem diagonalChartDehom_diagonalPolynomial :
    diagonalChartDehom i (diagonalPolynomial n a) =
      C (a i : K) + ∑ j : {j : Fin 3 // j ≠ i}, C (a j : K) * X j ^ n := by
  rw [diagonalPolynomial, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [map_mul, map_pow, diagonalChartDehom_C, diagonalChartDehom_X_self, one_pow, mul_one]
  congr 1
  rw [Finset.sum_subtype (p := fun j : Fin 3 ↦ j ≠ i) _ (fun j ↦ by simp)
    (fun j ↦ C (a j : K) * diagonalChartDehom i (X j) ^ n)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [diagonalChartDehom_X_ne]

private def evalChartQuot : MvPolynomial (Fin 3) K →+* T :=
  (Ideal.Quotient.mk _).comp (diagonalChartDehom i).toRingHom

private def evalSurfaceQuot : R →+* T :=
  Ideal.Quotient.lift _ (evalChartQuot n a i) <| by
    intro p hp
    have h : diagonalIdeal n a ≤ RingHom.ker (evalChartQuot n a i) := by
      rw [diagonalIdeal, Ideal.span_le]
      intro f hf
      obtain rfl : f = diagonalPolynomial n a := hf
      change Ideal.Quotient.mk _ (diagonalChartDehom i (diagonalPolynomial n a)) = 0
      rw [diagonalChartDehom_diagonalPolynomial]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    exact h hp

private theorem evalSurfaceQuot_X : evalSurfaceQuot n a i x = 1 := by
  change Ideal.Quotient.mk _ (diagonalChartDehom i (X i)) = 1
  rw [diagonalChartDehom_X_self, map_one]

private def dehomRingHom : H →+* T :=
  (Localization.awayLift (evalSurfaceQuot n a i) x
      (isUnit_iff_exists_inv.mpr ⟨1, by rw [evalSurfaceQuot_X, mul_one]⟩)).comp ε

private theorem dehomRingHom_mk (d : ℕ) (p : MvPolynomial (Fin 3) K) (hp : p.IsHomogeneous d) :
    dehomRingHom n a i (Away.mk B (diagonalCoordClass_mem i) d (q p)
      (by rw [Nat.nsmul_eq_mul, mul_one]; exact GradedRingHom.map_mem q hp)) =
      Ideal.Quotient.mk _ (diagonalChartDehom i p) := by
  simp only [dehomRingHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk]
  rw [Localization.awayLift_mk (evalSurfaceQuot n a i) x (q p) 1
    (by rw [evalSurfaceQuot_X, mul_one]), one_pow, mul_one]
  rfl

/-- The coefficient map to the homogeneous localization, via the degree-zero piece. -/
def diagonalChartCoeff : K →+* H :=
  (fromZeroRingHom B (Submonoid.powers x)).comp
    ((GradedRingHom.gradedZeroRingHom q).comp (algebraMap K (A 0)))

private theorem diagonalChartCoeff_eq_mk (b : K) : diagonalChartCoeff n a i b =
    Away.mk B (diagonalCoordClass_mem i) 0 (q (C b))
      (by rw [zero_smul]; exact GradedRingHom.map_mem q (isHomogeneous_C _ _)) := by
  apply val_injective (Submonoid.powers x)
  rw [Away.val_mk]
  change Localization.mk (q (C b)) (1 : Submonoid.powers x) = Localization.mk _ _
  exact congrArg (Localization.mk (q (C b))) (Subtype.ext (pow_zero x).symm)

private def ratioEval : MvPolynomial (Fin 3) K →+* H :=
  eval₂Hom (diagonalChartCoeff n a i) (diagonalChartRatio n a i)

private def affineEval : P →+* H :=
  eval₂Hom (diagonalChartCoeff n a i) fun j ↦ diagonalChartRatio n a i j

private theorem diagonalChartRatio_self : diagonalChartRatio n a i i = 1 := by
  apply val_injective (Submonoid.powers x)
  simp [diagonalChartRatio_eq_mk]

private theorem affineEval_dehom (p : MvPolynomial (Fin 3) K) :
    affineEval n a i (diagonalChartDehom i p) = ratioEval n a i p := by
  apply MvPolynomial.hom_eq_hom ((affineEval n a i).comp (diagonalChartDehom i).toRingHom)
    (ratioEval n a i) _ _ p
  · ext b
    simp [affineEval, diagonalChartDehom, ratioEval]
  · intro j
    by_cases h : j = i
    · subst j
      simp [diagonalChartDehom_X_self, ratioEval, diagonalChartRatio_self]
    · simpa [ratioEval, affineEval] using
        congrArg (affineEval n a i) (diagonalChartDehom_X_ne (K := K) i (⟨j, h⟩ : {j // j ≠ i}))

private theorem eval₂_mul_coord {U : Type*} [CommSemiring U] {p : MvPolynomial (Fin 3) K}
    {d : ℕ} (hp : p.IsHomogeneous d) (f : K →+* U) (v : Fin 3 → U) (c : U) :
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

private theorem diagonalChartRatio_mul (j : Fin 3) : (diagonalChartRatio n a i j).val * l x =
    l (diagonalCoordClass n a j) := by
  simpa only [diagonalChartRatio_eq_mk, Away.val_mk, pow_one, Localization.mk_eq_mk'] using
    (IsLocalization.mk'_spec S (diagonalCoordClass n a j)
      (⟨x, ⟨1, pow_one _⟩⟩ : Submonoid.powers x))

private theorem ratioEval_mul_pow (p : MvPolynomial (Fin 3) K) {d : ℕ} (hp : p.IsHomogeneous d) :
    (ratioEval n a i p).val * l x ^ d = l (q p) := by
  let f : MvPolynomial (Fin 3) K →+* S := RingHom.comp l (GradedRingHom.toRingHom q)
  let g : K →+* S := f.comp MvPolynomial.C
  have hg : RingHom.comp ε (diagonalChartCoeff n a i) = g := by
    ext b
    change Localization.mk (q (C b)) 1 = l (q (C b))
    rw [Localization.mk_one_eq_algebraMap]
  have h₁ : RingHom.comp ε (ratioEval n a i) =
      eval₂Hom g (fun j ↦ (diagonalChartRatio n a i j).val) := by
    apply RingHom.ext
    exact MvPolynomial.hom_eq_hom _ _
      (by ext b; simpa [ratioEval] using DFunLike.congr_fun hg b) (by simp [ratioEval])
  have h₂ : eval₂Hom g (fun j ↦ (diagonalChartRatio n a i j).val * l x) = f := by
    apply RingHom.ext
    exact MvPolynomial.hom_eq_hom _ _ (by ext b; simp [g])
      (fun j ↦ by simpa [f] using diagonalChartRatio_mul n a i j)
  change (RingHom.comp ε (ratioEval n a i) p) * l x ^ d = f p
  rw [h₁, ← h₂]
  exact eval₂_mul_coord hp g _ _

private theorem ratioEval_eq_mk (p : MvPolynomial (Fin 3) K) {d : ℕ} (hp : p.IsHomogeneous d) :
    ratioEval n a i p = Away.mk B (diagonalCoordClass_mem i) d (q p)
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
    have h : Ideal.span {C (a i : K) + ∑ j : {j : Fin 3 // j ≠ i}, C (a j : K) * X j ^ n} ≤
        RingHom.ker (affineEval n a i) := by
      rw [Ideal.span_le]
      intro f hf
      obtain rfl : f = _ := hf
      change affineEval n a i _ = 0
      rw [← diagonalChartDehom_diagonalPolynomial n a i, affineEval_dehom, ratioEval_eq_mk _ _ _ _
        (diagonalPolynomial_isHomogeneous n a)]
      have hz : q (diagonalPolynomial n a) = 0 :=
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
    simp only [RingHom.comp_apply, affineEval, eval₂Hom_C, diagonalChartCoeff_eq_mk,
      dehomRingHom_mk _ _ _ 0 (C b) (isHomogeneous_C _ _), diagonalChartDehom_C]
  · intro j
    have h := dehomRingHom_mk n a i 1 (X j.val) (isHomogeneous_X _ _)
    simpa [affineEval, diagonalChartRatio_eq_mk, diagonalChartDehom_X_ne] using h

private theorem homogenRingHom_left_inv : Function.LeftInverse (homogenRingHom n a i)
    (dehomRingHom n a i) := by
  intro z
  obtain ⟨d, r, hr, rfl⟩ := Away.mk_surjective B (diagonalCoordClass_mem i) z
  have hr' : ∃ p ∈ A (d • (1 : ℕ)), q p = r := hr
  obtain ⟨p, hp, rfl⟩ := hr'
  have hh : p ∈ A d := by simpa only [Nat.nsmul_eq_mul, mul_one] using hp
  have h : p.IsHomogeneous d := hh
  rw [dehomRingHom_mk n a i d p h]
  change affineEval n a i (diagonalChartDehom i p) = _
  rw [affineEval_dehom, ratioEval_eq_mk n a i p h]

/-- The standard chart of the diagonal curve, with coordinates given by the projective ratios. -/
def diagonalChart : DiagonalChartPresentation n a i where
  equiv := { dehomRingHom n a i with
    invFun := homogenRingHom n a i
    left_inv := homogenRingHom_left_inv n a i
    right_inv := homogenRingHom_right_inv n a i }
  ratio j := by
    change dehomRingHom n a i (diagonalChartRatio n a i j) = _
    have h := dehomRingHom_mk n a i 1 (X j.val) (isHomogeneous_X _ _)
    simpa [diagonalChartRatio_eq_mk, diagonalChartDehom_X_ne] using h

/-- Dehomogenizing a homogeneous fraction sets the distinguished coordinate to one. -/
theorem diagonalChart_mk (d : ℕ) (p : MvPolynomial (Fin 3) K) (hp : p.IsHomogeneous d) :
    (diagonalChart n a i).equiv (Away.mk B (diagonalCoordClass_mem i) d (q p)
      (by rw [Nat.nsmul_eq_mul, mul_one]; exact GradedRingHom.map_mem q hp)) =
      Ideal.Quotient.mk _ (diagonalChartDehom i p) :=
  dehomRingHom_mk n a i d p hp

/-- Dehomogenization respects the coefficient map. -/
theorem diagonalChart_coeff (b : K) :
    (diagonalChart n a i).equiv (diagonalChartCoeff n a i b) = algebraMap K T b := by
  rw [diagonalChartCoeff_eq_mk, diagonalChart_mk n a i 0 (C b) (isHomogeneous_C _ _),
    diagonalChartDehom_C]
  rfl

private theorem coefficient_map_away (b : K) :
    Away.map q (X i) (fromZeroRingHom A (Submonoid.powers (X i)) (algebraMap K (A 0) b)) =
      diagonalChartCoeff n a i b := by
  let c : A 0 := algebraMap K (A 0) b
  change Away.map q (X i) (HomogeneousLocalization.mk ⟨0, c, 1, Submonoid.one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, GradedRingHom.gradedZeroRingHom q c, 1, Submonoid.one_mem _⟩
  rw [Away.map, HomogeneousLocalization.map_mk]
  apply val_injective (Submonoid.powers x)
  change Localization.mk (q c) (⟨q 1, _⟩ : Submonoid.powers x) = Localization.mk (q c) 1
  exact congrArg (Localization.mk (q c)) (Subtype.ext (map_one q))

end ChartRing

section ChartStructure

variable {K : Type} [Field K] (n : ℕ) (a : Fin 3 → Kˣ) (i : Fin 3)

local notation "A" => homogeneousSubmodule (Fin 3) K
local notation "B" => diagonalGrading n a
local notation "q" => diagonalQuotient n a
local notation "x" => diagonalCoordClass n a i
local notation "H" => Away B x
local notation "T" => DiagonalChartRing n a i

/-- The canonical chart inclusion lies over the scalar map from the base field. -/
theorem diagonalChart_toSpec :
    (diagonalChart n a i).ι ≫ diagonalCurveToSpec n a = Spec.algebraMap K T := by
  let dehom : H →+* T := (diagonalChart n a i).equiv.toRingHom
  let awayQuot : Away A (X i) →+* H := Away.map q (X i)
  let fromZero : A 0 →+* Away A (X i) := fromZeroRingHom A (Submonoid.powers (X i))
  have hcoeff : dehom.comp (awayQuot.comp (fromZero.comp (algebraMap K (A 0)))) =
      algebraMap K T := by
    apply RingHom.ext
    intro b
    change (diagonalChart n a i).equiv (Away.map q (X i)
      (fromZeroRingHom A (Submonoid.powers (X i)) (algebraMap K (A 0) b))) = algebraMap K T b
    rw [coefficient_map_away, diagonalChart_coeff]
  change (Spec.map (CommRingCat.ofHom dehom) ≫ Proj.awayι B x (diagonalCoordClass_mem i)
    Nat.one_pos) ≫
    (Proj.map q (diagonal_irrelevant_le_map n a) ≫
      (Proj.toSpecZero A ≫ Spec.algebraMap K (A 0))) = _
  rw [Category.assoc, Proj.awayι_comp_map_assoc q (diagonal_irrelevant_le_map n a)
    (by decide : 0 < (1 : ℕ)) (X i) (isHomogeneous_X K i),
    Proj.awayι_toSpecZero_assoc A (X i) (isHomogeneous_X K i) (by decide)]
  change Spec.map (CommRingCat.ofHom dehom) ≫ Spec.map (CommRingCat.ofHom awayQuot) ≫
    Spec.map (CommRingCat.ofHom fromZero) ≫ Spec.map (CommRingCat.ofHom (algebraMap K (A 0))) =
      Spec.map (CommRingCat.ofHom (algebraMap K T))
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, hcoeff]

end ChartStructure

section Cover

variable {K : Type*} [Field K] {n : ℕ} {a : Fin 3 → Kˣ}

instance {i : Fin 3} (c : DiagonalChartPresentation n a i) : IsOpenImmersion c.ι := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom c.equiv.toRingHom) ≫
    Proj.awayι (diagonalGrading n a) (diagonalCoordClass n a i) (diagonalCoordClass_mem i)
      Nat.one_pos)
  have : IsIso (Spec.map (CommRingCat.ofHom c.equiv.toRingHom)) := by
    change IsIso (Spec.map c.equiv.toCommRingCatIso.hom)
    infer_instance
  exact IsOpenImmersion.comp _ _

private theorem chart_range {i : Fin 3} (c : DiagonalChartPresentation n a i) :
    c.ι.opensRange = Proj.basicOpen (diagonalGrading n a) (diagonalCoordClass n a i) := by
  let e := Spec.map (CommRingCat.ofHom c.equiv.toRingHom)
  let g := Proj.awayι (diagonalGrading n a) (diagonalCoordClass n a i) (diagonalCoordClass_mem i)
    Nat.one_pos
  have : IsIso e := by
    change IsIso (Spec.map c.equiv.toCommRingCatIso.hom)
    infer_instance
  have : IsOpenImmersion (e ≫ g) := IsOpenImmersion.comp _ _
  change (e ≫ g).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Proj.opensRange_awayι _ _ _ _

private theorem chart_sSup_eq_top :
    ⨆ i, Proj.basicOpen (diagonalGrading n a) (diagonalCoordClass n a i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, diagonalCoordClass_mem i⟩) ?_
  apply top_le_iff.mp
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let A := diagonalGrading n a
  let q := diagonalQuotient n a
  change q p ∈ Algebra.adjoin (A 0) (Set.range (diagonalCoordClass n a))
  induction p using MvPolynomial.induction_on with
  | C b =>
    let r : A 0 := ⟨q (C b), q.map_mem (isHomogeneous_C _ b)⟩
    exact Subalgebra.algebraMap_mem _ r
  | add p q' hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The chart presentations give an affine open cover of the diagonal curve. -/
@[expose] def diagonalChartCover (charts : ∀ i, DiagonalChartPresentation n a i) :
    (diagonalCurve n a).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 3)
    (fun i ↦ Spec (.of (DiagonalChartRing n a i))) (fun i ↦ (charts i).ι) (by
      intro x
      have hx : x ∈ ⨆ i, (charts i).ι.opensRange := by
        simp only [chart_range]
        change (x : Proj (diagonalGrading n a)) ∈
          (⨆ i, Proj.basicOpen (diagonalGrading n a) (diagonalCoordClass n a i))
        rw [chart_sSup_eq_top]
        trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      obtain ⟨y, hy⟩ := hi
      exact ⟨i, y, hy⟩)
    (fun i ↦ inferInstanceAs (IsOpenImmersion (charts i).ι))

end Cover

end

end AbcDConjecture.Remarks.Fermat
