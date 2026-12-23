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
public import AbcDConjecture.Geometry.Plane.Surface
public import AbcDConjecture.Geometry.Plane.SurfaceCharts
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Charts
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Model
public import AbcDConjecture.Remarks.Fermat.PlaneMap.Projection
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Sober
import all AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal
import all AbcDConjecture.Remarks.Fermat.PlaneMap.Diagonal.Charts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.CategoryTheory.EpiMono
import Mathlib.Data.Fin.SuccPred
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Lifting a retained chart to a diagonal plane curve

A tuple on a standard chart of the signed surface gives a point on the corresponding
chart of the diagonal curve if its retained coordinates satisfy the diagonal equation.
The chart maps into the plane agree on homogeneous fractions because their dehomogenized
polynomial evaluations agree on each variable. For an integral source this comparison
at the generic point gives a lift on the entire scheme.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace AbcDConjecture.Remarks.Fermat

open Plane

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

section Evaluation

variable {K F : Type*} [Field K] [CommRing F] [Algebra K F] {k : ℕ}
  {b : Fin 3 → Kˣ} {j₀ : Fin 3} (v : Fin 3 → F)

private theorem aeval_comp_diagonalChartDehom (hv : v j₀ = 1) :
    (aeval (fun t : {t : Fin 3 // t ≠ j₀} ↦ v t)).comp (diagonalChartDehom (K := K) j₀) =
      aeval v := by
  apply MvPolynomial.algHom_ext
  intro t
  by_cases ht : t = j₀
  · subst t
    simp [diagonalChartDehom, hv]
  · simp [diagonalChartDehom, ht]

/-- Evaluate the normalized retained coordinates on the affine diagonal chart. -/
public def diagonalChartEval (hv : v j₀ = 1)
    (hzero : ∑ t, algebraMap K F (b t : K) * v t ^ k = 0) : DiagonalChartRing k b j₀ →ₐ[K] F := by
  let e : MvPolynomial {t : Fin 3 // t ≠ j₀} K →ₐ[K] F := aeval (fun t ↦ v t)
  refine Ideal.Quotient.liftₐ _ e ?_
  have hz : e (diagonalChartDehom j₀ (diagonalPolynomial k b)) = 0 := by
    change (e.comp (diagonalChartDehom j₀)) (diagonalPolynomial k b) = 0
    rw [show e.comp (diagonalChartDehom j₀) = aeval v from aeval_comp_diagonalChartDehom v hv]
    simpa only [diagonalPolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X] using hzero
  intro p hp
  have hker : Ideal.span {diagonalChartDehom j₀ (diagonalPolynomial k b)} ≤
      RingHom.ker e.toRingHom := (Ideal.span_singleton_le_iff_mem _).mpr hz
  exact RingHom.mem_ker.mp (hker (by simpa only [diagonalChartDehom_diagonalPolynomial] using hp))

/-- The chart evaluation takes each generator to the corresponding normalized coordinate. -/
@[simp] public theorem diagonalChartEval_X (hv : v j₀ = 1)
    (hzero : ∑ t, algebraMap K F (b t : K) * v t ^ k = 0) (t : {t : Fin 3 // t ≠ j₀}) :
    diagonalChartEval v hv hzero (Ideal.Quotient.mk _ (X t)) = v t := by
  unfold diagonalChartEval
  exact (Ideal.Quotient.liftₐ_apply ..).trans ((Ideal.Quotient.lift_mk ..).trans (aeval_X _ _))

end Evaluation

section RetainedChart

variable {K : Type} [Field K] {k : ℕ} {a : Fin 4 → Kˣ} {b : Fin 3 → Kˣ}
  {l : Fin 4} {j₀ : Fin 3}

local notation "j" => l.succAbove j₀
local notation "A" => homogeneousSubmodule (Fin 3) K
local notation "B" => signedSurfaceGrading k a
local notation "f" => coordinateProjectionGraded k a l
local notation "s" => (X (R := K) j₀)

private def retainedAwayMapAt {t : signedSurfaceRing k a} (h : f s = t) :
    Away A s →+* Away B t := h ▸ Away.map f s

private theorem retainedAwayMapAt_mk {t : signedSurfaceRing k a} (ht : t ∈ B 1) (h : f s = t)
    (d : ℕ) (p : MvPolynomial (Fin 3) K) (hp : p ∈ A (d • (1 : ℕ))) :
    retainedAwayMapAt h (Away.mk A (isHomogeneous_X K j₀) d p hp) =
      Away.mk B ht d (f p) (GradedRingHom.map_mem f hp) := by
  subst t
  exact Away.map_mk f s (isHomogeneous_X K j₀) d p hp

private theorem awayι_comp_projection {t : signedSurfaceRing k a} (ht : t ∈ B 1) (h : f s = t)
    (hk : 0 < k) :
    Proj.awayι B t ht Nat.one_pos ≫ coordinateProjection k a l hk =
      Spec.map (CommRingCat.ofHom (retainedAwayMapAt h)) ≫
        Proj.awayι A s (isHomogeneous_X K j₀) Nat.one_pos := by
  subst t
  exact awayι_comp_coordinateProjection k a l hk j₀

private theorem diagonalChart_comp_ι :
    (diagonalChart k b j₀).ι ≫ diagonalCurveι k b =
      Spec.map (CommRingCat.ofHom ((diagonalChart k b j₀).equiv.toRingHom.comp
        (Away.map (diagonalQuotient k b) s))) ≫
        Proj.awayι A s (isHomogeneous_X K j₀) Nat.one_pos := by
  let q := diagonalQuotient k b
  change (Spec.map (CommRingCat.ofHom (diagonalChart k b j₀).equiv.toRingHom) ≫
    Proj.awayι _ (q s) (q.map_mem (isHomogeneous_X K j₀)) Nat.one_pos) ≫
    Proj.map q (diagonal_irrelevant_le_map k b) = _
  rw [Category.assoc, Proj.awayι_comp_map q (diagonal_irrelevant_le_map k b) Nat.one_pos s
    (isHomogeneous_X K j₀)]
  simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem canonicalChart_comp_projection (hk : 0 < k) :
    (canonicalChart k a j).ι ≫ coordinateProjection k a l hk =
      Spec.map (CommRingCat.ofHom ((canonicalChart k a j).equiv.toRingHom.comp
        (retainedAwayMapAt (coordinateProjectionGraded_X k a l j₀)))) ≫
        Proj.awayι A s (isHomogeneous_X K j₀) Nat.one_pos := by
  let d := Spec.map (CommRingCat.ofHom (canonicalChart k a j).equiv.toRingHom)
  let jS := Proj.awayι B (coordClass k a j) (coordClass_mem j) Nat.one_pos
  let jP := Proj.awayι A s (isHomogeneous_X K j₀) Nat.one_pos
  let p := Spec.map (CommRingCat.ofHom (retainedAwayMapAt (coordinateProjectionGraded_X k a l j₀)))
  let g : Proj B ⟶ Proj A := coordinateProjection k a l hk
  have hstep : jS ≫ g = p ≫ jP :=
    awayι_comp_projection (coordClass_mem j) (coordinateProjectionGraded_X k a l j₀) hk
  calc
    _ = (d ≫ jS) ≫ g := rfl
    _ = d ≫ jS ≫ g := Category.assoc _ _ _
    _ = d ≫ p ≫ jP := congrArg (fun h ↦ d ≫ h) hstep
    _ = _ := by simp only [← Category.assoc, d, p, jP, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

variable {F : Type} [CommRing F] [Algebra K F]

/-- The signed-surface and diagonal-curve chart maps agree in the plane when the surface
evaluation is projected away from `l` and the diagonal evaluation uses its retained coordinates. -/
public theorem retainedChart_projection_eq_diagonalChart (hk : 0 < k) (w : Fin 4 → F)
    (ev : SurfaceChartRing k a j →ₐ[K] F)
    (hev : ∀ r : {r : Fin 4 // r ≠ j}, ev (Ideal.Quotient.mk _ (X r)) = w r)
    (evT : DiagonalChartRing k b j₀ →ₐ[K] F)
    (hevT : ∀ t : {t : Fin 3 // t ≠ j₀}, evT (Ideal.Quotient.mk _ (X t)) = w (l.succAbove t)) :
    Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ (canonicalChart k a j).ι ≫
        coordinateProjection k a l hk =
      Spec.map (CommRingCat.ofHom evT.toRingHom) ≫ (diagonalChart k b j₀).ι ≫
        diagonalCurveι k b := by
  let e := coordinateProjectionGraded_X k a l j₀
  have hpoly : (ev.comp (Ideal.Quotient.mkₐ K _)).comp ((chartDehom j).comp (rename l.succAbove)) =
      (evT.comp (Ideal.Quotient.mkₐ K _)).comp (diagonalChartDehom j₀) := by
    apply MvPolynomial.algHom_ext
    intro t
    by_cases ht : t = j₀
    · subst t
      simp [chartDehom, diagonalChartDehom]
    · have ht' : l.succAbove t ≠ j := fun h ↦ ht (Fin.succAbove_right_injective h)
      simp only [AlgHom.comp_apply, rename_X, chartDehom, diagonalChartDehom, aeval_X,
        dite_eq_right ht, dite_eq_right ht']
      exact (hev ⟨_, ht'⟩).trans (hevT ⟨_, ht⟩).symm
  let qS := (canonicalChart k a j).equiv.toRingHom.comp (retainedAwayMapAt e)
  let qT := (diagonalChart k b j₀).equiv.toRingHom.comp (Away.map (diagonalQuotient k b) s)
  have hRing : ev.toRingHom.comp qS = evT.toRingHom.comp qT := by
    apply RingHom.ext
    intro z
    obtain ⟨d, p, hp, rfl⟩ := Away.mk_surjective A (isHomogeneous_X K j₀) z
    have hp' : p.IsHomogeneous d := (mem_homogeneousSubmodule d p).mp
      (by simpa only [Nat.nsmul_eq_mul, mul_one] using hp)
    let eS := fun z ↦ ev ((canonicalChart k a j).equiv z)
    let eT := fun z ↦ evT ((diagonalChart k b j₀).equiv z)
    have hS := congrArg eS (retainedAwayMapAt_mk (coordClass_mem j) e d p hp)
    have hS' := congrArg ev
      (canonicalChart_mk k a j d (rename l.succAbove p) hp'.rename_isHomogeneous)
    have hT := congrArg eT (Away.map_mk (diagonalQuotient k b) s (isHomogeneous_X K j₀) d p hp)
    have hT' := congrArg evT (diagonalChart_mk k b j₀ d p hp')
    exact hS.trans (hS'.trans ((DFunLike.congr_fun hpoly p).trans (hT.trans hT').symm))
  let p := Proj.awayι A s (isHomogeneous_X K j₀) Nat.one_pos
  calc
    _ = Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ Spec.map (CommRingCat.ofHom qS) ≫ p :=
      congrArg (fun h ↦ Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ h)
        (canonicalChart_comp_projection hk)
    _ = Spec.map (CommRingCat.ofHom (ev.toRingHom.comp qS)) ≫ p :=
      (Spec.map_comp_assoc (CommRingCat.ofHom qS) (CommRingCat.ofHom ev.toRingHom) p).symm
    _ = Spec.map (CommRingCat.ofHom (evT.toRingHom.comp qT)) ≫ p :=
      congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ) ≫ p) hRing
    _ = Spec.map (CommRingCat.ofHom evT.toRingHom) ≫ Spec.map (CommRingCat.ofHom qT) ≫ p :=
      Spec.map_comp_assoc (CommRingCat.ofHom qT) (CommRingCat.ofHom evT.toRingHom) p
    _ = _ := congrArg (fun h ↦ Spec.map (CommRingCat.ofHom evT.toRingHom) ≫ h)
      diagonalChart_comp_ι.symm

end RetainedChart

section Lift

variable {K : Type} [Field K] {k : ℕ} {a : Fin 4 → Kˣ} {Y : Scheme.{0}} [IsIntegral Y]
  [Algebra K Y.functionField]

/-- A lift of the coordinate projection together with its affine map at the generic point. -/
public structure RetainedChartLift (hk : 0 < k) (i : Y ⟶ signedSurface k a) (l : Fin 4)
    (j₀ : Fin 3) (b : Fin 3 → Kˣ) (w : Fin 4 → Y.functionField) where
  /-- The global map to the diagonal plane curve. -/
  hom : Y ⟶ diagonalCurve k b
  /-- The evaluation homomorphism of the denominator chart. -/
  eval : DiagonalChartRing k b j₀ →ₐ[K] Y.functionField
  /-- The lift agrees with the coordinate projection into the plane. -/
  fac : hom ≫ diagonalCurveι k b = i ≫ coordinateProjection k a l hk
  /-- The images of the affine chart generators, in retained coordinate order. -/
  eval_X (t : {t : Fin 3 // t ≠ j₀}) : eval (Ideal.Quotient.mk _ (X t)) = w (l.succAbove t)
  /-- The affine evaluation represents the restriction of the lift to the generic point. -/
  generic_fac : Y.fromSpecStalk (genericPoint Y) ≫ hom =
    Spec.map (CommRingCat.ofHom eval.toRingHom) ≫ (diagonalChart k b j₀).ι

/-- Lift the coordinate projection once a normalized generic tuple satisfies the diagonal
relation on its retained coordinates. -/
public def retainedChartLift (hk : 0 < k) (i : Y ⟶ signedSurface k a) (l : Fin 4) (j₀ : Fin 3)
    (b : Fin 3 → Kˣ) (w : Fin 4 → Y.functionField) (hw : w (l.succAbove j₀) = 1)
    (ev : SurfaceChartRing k a (l.succAbove j₀) →ₐ[K] Y.functionField)
    (hev : ∀ r : {r : Fin 4 // r ≠ l.succAbove j₀}, ev (Ideal.Quotient.mk _ (X r)) = w r)
    (hgeneric : Y.fromSpecStalk (genericPoint Y) ≫ i =
      Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ (canonicalChart k a (l.succAbove j₀)).ι)
    (hzero : ∑ t, algebraMap K Y.functionField (b t : K) * w (l.succAbove t) ^ k = 0) :
    RetainedChartLift hk i l j₀ b w := by
  let evT := diagonalChartEval (fun t ↦ w (l.succAbove t)) hw hzero
  have hevT (t : {t : Fin 3 // t ≠ j₀}) :
      evT (Ideal.Quotient.mk _ (X t)) = w (l.succAbove t) := diagonalChartEval_X _ hw hzero t
  let f := i ≫ coordinateProjection k a l hk
  let g := Spec.map (CommRingCat.ofHom evT.toRingHom) ≫ (diagonalChart k b j₀).ι
  have hcomp : Y.fromSpecStalk (genericPoint Y) ≫ f = g ≫ diagonalCurveι k b := by
    dsimp only [f, g]
    rw [← Category.assoc, hgeneric, Category.assoc, Category.assoc]
    exact retainedChart_projection_eq_diagonalChart hk w ev hev evT hevT
  have hpoint : f (genericPoint Y) ∈ diagonalZeroLocus k b := by
    rw [← range_diagonalCurveι]
    let z := IsLocalRing.closedPoint (Y.presheaf.stalk (genericPoint Y))
    refine ⟨g z, ?_⟩
    have he := congrArg
      (fun h : Spec (.of Y.functionField) ⟶ Proj (homogeneousSubmodule (Fin 3) K) ↦ h z) hcomp
    have h₁ := Scheme.Hom.comp_apply g (diagonalCurveι k b) z
    have h₂ := Scheme.Hom.comp_apply (Y.fromSpecStalk (genericPoint Y)) f z
    have h₃ : Y.fromSpecStalk (genericPoint Y) z = genericPoint Y :=
      Scheme.fromSpecStalk_closedPoint
    exact h₁.symm.trans (he.symm.trans (h₂.trans (congrArg f h₃)))
  let μ := diagonalCurveLiftGeneric f hpoint
  have hμ : μ ≫ diagonalCurveι k b = f := diagonalCurveLiftGeneric_fac f hpoint
  refine ⟨μ, evT, hμ, hevT, ?_⟩
  apply (cancel_mono (diagonalCurveι k b)).1
  rw [Category.assoc, hμ]
  exact hcomp

/-- The retained-chart lift for the tuple obtained by dividing by a nonzero retained coordinate. -/
public def retainedChartLift_of_ratios (hk : 0 < k) (i : Y ⟶ signedSurface k a) (l : Fin 4)
    (j₀ : Fin 3) (b : Fin 3 → Kˣ) (x : Fin 4 → Y.functionField) (hx : x (l.succAbove j₀) ≠ 0)
    (ev : SurfaceChartRing k a (l.succAbove j₀) →ₐ[K] Y.functionField)
    (hev : ∀ r : {r : Fin 4 // r ≠ l.succAbove j₀},
      ev (Ideal.Quotient.mk _ (X r)) = x r / x (l.succAbove j₀))
    (hgeneric : Y.fromSpecStalk (genericPoint Y) ≫ i =
      Spec.map (CommRingCat.ofHom ev.toRingHom) ≫ (canonicalChart k a (l.succAbove j₀)).ι)
    (hzero : ∑ t, algebraMap K Y.functionField (b t : K) *
      (x (l.succAbove t) / x (l.succAbove j₀)) ^ k = 0) :
    RetainedChartLift hk i l j₀ b (fun r ↦ x r / x (l.succAbove j₀)) :=
  retainedChartLift hk i l j₀ b _ (div_self hx) ev hev hgeneric hzero

end Lift

end

end AbcDConjecture.Remarks.Fermat
