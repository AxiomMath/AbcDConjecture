/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectivePoints
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.RationalWeights
import AbcDConjecture.Descent.Patch
import AbcDConjecture.Extended.Five.ResolvedSurface
import AbcDConjecture.Geometry.Threshold.CoordinateHeight
import AbcDConjecture.Geometry.Threshold.Exponentiate
import AbcDConjecture.Geometry.Threshold.IntegralCount
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjectiveModel
import AbcDConjecture.Geometry.Threshold.ReferenceLine
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.WeilMachine
import AbcDConjecture.Vojta.Geometry.Birational.BigPullback
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Birational.Resolution
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import all AbcDConjecture.Vojta.Geometry.OpenHeight.NoetherianDescent
import AbcDConjecture.Vojta.Statements
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The surface height patch in Theorem 7.1 -/

open AlgebraicGeometry CategoryTheory MvPolynomial UniqueFactorizationMonoid

namespace AbcDConjecture.Extended

open Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

open Vojta.Geometry
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (comp_lineMap lineMap)

private theorem five_surface_patch_of_effective {Y V : Scheme.{0}} [IsIntegral Y]
    (i : Y ⟶ Proj (homogeneousSubmodule (Fin 4) ℚ)) [IsClosedImmersion i]
    (f : V ⟶ Y) (hf : Resolves (i ≫ projection ℚ 4) (i ⁻¹' coordinateBoundary ℚ 4) f)
    (he : QEff (logCanonical ((f ≫ i) ≫ projection ℚ 4) ((f ≫ i) ⁻¹' coordinateBoundary ℚ 4) ^
      3 / lineMap (f ≫ i) (referenceO1 ℚ 4))) (ε : ℝ) (hε : 0 < ε) :
    ∃ (Z : Set Y) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x),
        let p := fieldCoordinatePoint (k := ℚ) (fun j : Fin 4 ↦ (x j.succ : ℚ)) 0
          (Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _)))
        p.val (IsLocalRing.closedPoint ℚ) ∈ i '' Zᶜ →
          (Finset.univ.sup (fun j ↦ (x j).natAbs) : ℕ) ≤
            C * ((radical (∏ j, (x j).natAbs) : ℕ) : ℝ) ^ (3 * (1 + ε)) := by
  classical
  let π := projection ℚ 4
  let D := coordinateBoundary ℚ 4
  let g := f ≫ i
  have hD : IsClosed D := ProjectiveSpectrum.isClosed_zeroLocus _ _
  let : IsIntegral V := hf.integral
  have hpre : g ⁻¹' D = f ⁻¹' (i ⁻¹' D) := by
    ext y
    simp only [Set.mem_preimage, g, Scheme.Hom.comp_apply]
  have hsnc : SNC (g ≫ π) (g ⁻¹' D) := by
    rw [hpre, show g ≫ π = f ≫ i ≫ π from Category.assoc ..]
    exact hf.snc
  let : Smooth (g ≫ π) := hsnc.smooth
  let : IsProper π := projection_isProper ℚ 4
  let : IsProper (i ≫ π) := inferInstance
  let : IsProjective (f ≫ i ≫ π) := hf.projective
  let : IsProper (f ≫ i ≫ π) := IsProjective.isProper _
  let : IsProper (g ≫ π) := by simpa only [g, Category.assoc] using ‹IsProper (f ≫ i ≫ π)›
  let : IsProper f := IsProper.of_comp f (i ≫ π)
  let : CompactSpace (Proj (homogeneousSubmodule (Fin 4) ℚ)) :=
    QuasiCompact.compactSpace_of_compactSpace π
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (i ≫ π)
  let : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (i ≫ π)
  obtain ⟨-, ⟨H, hH⟩, hamp⟩ := reference_line ℚ 4 (by decide)
  have hRep := reference_represents 4 ℚ (by decide) hH
  have hbig : Big (lineMap g (referenceO1 ℚ 4)) := by
    rw [show g = f ≫ i from rfl, comp_lineMap]
    exact ((hRep.ample_iff.mp (hamp H hH)).pull_affine i).big.pull_birat hf.birat
  obtain ⟨M, -, hcount⟩ := integral_count 4 (by decide)
  obtain ⟨h, hh, hheight⟩ := coordinate_height 4 (by decide) H hH
  obtain ⟨u, hu, B, hB⟩ := hRep.isWeil_of_weil hh
  let e : ℝ := 3 * (1 + ε)
  let c : ℝ := 1 / e
  have hepos : 0 < e := by dsimp [e]; positivity
  have hc : 0 < c := one_div_pos.mpr hepos
  have hce : c < 1 / (3 : ℝ) := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    dsimp [e]
    linarith
  obtain ⟨W, hW, hWne, C, hpatch⟩ := Descent.exists_height_patch π g hD hsnc.nc M hu hbig
    (a := 1) (b := 3) (c := c) (by decide) (by simpa using hce)
    (by simpa only [pow_one] using he)
  obtain ⟨Z, hZ, hZne, hlift⟩ := OpenHeight.lifts i hf.birat hW hWne
  refine ⟨Z, Real.exp (e * (C + c * B)), hZ, hZne, fun x hx ↦ ?_⟩
  let a : Fin 4 → ℚ := fun j ↦ (x j.succ : ℚ)
  have ha : a 0 ≠ 0 := Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _))
  let p := fieldCoordinatePoint a 0 ha
  change p.val (IsLocalRing.closedPoint ℚ) ∈ i '' Zᶜ → _
  rintro ⟨y, hy, hyp⟩
  have hpπ : p.val ≫ π = 𝟙 _ := by simpa [Spec.algebraMap] using p.property
  let : Mono (p.val ≫ π) := hpπ.symm ▸ inferInstanceAs (Mono (𝟙 (Spec (.of ℚ))))
  let : Mono p.val := mono_of_mono p.val π
  obtain ⟨v, hv, hvW, -, -⟩ := hlift y hy p.val hyp.symm
  let w : Vojta.Pt (g ≫ π) ℚ := ⟨v, by rw [← Category.assoc, hv, p.property]⟩
  have hw : OpenHeight.pushforwardPt g w = p := Subtype.ext hv
  have hsupport : g (w.val (IsLocalRing.closedPoint ℚ)) = p.val (IsLocalRing.closedPoint ℚ) :=
    congrArg (fun q : Spec (.of ℚ) ⟶ _ ↦ q (IsLocalRing.closedPoint ℚ)) hv
  -- The same minor equations identify the input point for the count and the height.
  have hmin (j k : Fin 4) : p.val (IsLocalRing.closedPoint ℚ) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin 4) ℚ)
        {MvPolynomial.C (a j) * X k - MvPolynomial.C (a k) * X j} := by
    have hm := (isHomogeneous_C_mul_X (a j) k).sub (isHomogeneous_C_mul_X (a k) j)
    exact (fieldCoordinatePoint_mem_zeroLocus a 0 ha hm).mpr (by simp [mul_comm])
  let q : Vojta.AlgPt π := ⟨Spec.algebraMap ℚ (AlgebraicClosure ℚ) ≫ p.val, by
    rw [Category.assoc, hpπ, Category.comp_id]⟩
  have hq : q.val (IsLocalRing.closedPoint (AlgebraicClosure ℚ)) =
      p.val (IsLocalRing.closedPoint ℚ) :=
    congrArg p.val (Subsingleton.elim _ _)
  have hdiff := hB q
  rw [hheight x hx q (fun j k ↦ hq.symm ▸ hmin j k), hq] at hdiff
  have hlog := hpatch w hvW
  rw [hw, hsupport, hcount ℚ x hx p hmin,
    Vojta.Unbounded.radical_intCast_eq_log_radical x
      (fun j ↦ hx.1 j (Finset.mem_univ j)) hx.2.2] at hlog
  have hhpos : 0 < (Finset.univ.sup (fun j ↦ (x j).natAbs) : ℕ) :=
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hx.1 0 (Finset.mem_univ _)))).trans_le
      (Finset.le_sup (f := fun j ↦ (x j).natAbs) (Finset.mem_univ (0 : Fin 5)))
  have hrpos : 0 < (radical (∏ j, (x j).natAbs) : ℕ) :=
    Nat.pos_of_ne_zero radical_ne_zero
  apply exponentiate (by exact_mod_cast hhpos) (by exact_mod_cast hrpos) hepos
  have hdiff' := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).2 hc.le
  rw [mul_sub] at hdiff'
  change c * _ ≤ _ + (C + c * B)
  linarith only [hdiff', hlog]

/-- On a dense open of each geometrically integral surface outside the excluded loci, three copies
of the ordinary radical suffice in proving Theorem 7.1. The open and constant precede `x`. -/
public theorem five_surface_patch {Y : Scheme.{0}}
    (i : Y ⟶ Proj (homogeneousSubmodule (Fin 4) ℚ)) [IsClosedImmersion i]
    [GeometricallyIntegral (i ≫ projection ℚ 4)] (hd : topologicalKrullDim Y = 2)
    (ho : ¬ Set.range i ⊆ coordinateBoundary ℚ 4 ∪ subsumLocus ℚ 4)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (Z : Set Y) (C : ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (x : Fin 5 → ℤ) (hx : IsPrimitiveRelation Finset.univ x),
        let p := fieldCoordinatePoint (k := ℚ) (fun j : Fin 4 ↦ (x j.succ : ℚ)) 0
          (Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _)))
        p.val (IsLocalRing.closedPoint ℚ) ∈ i '' Zᶜ →
          (Finset.univ.sup (fun j ↦ (x j).natAbs) : ℕ) ≤
            C * ((radical (∏ j, (x j).natAbs) : ℕ) : ℝ) ^ (3 * (1 + ε)) := by
  let π := projection ℚ 4
  let D := coordinateBoundary ℚ 4
  let : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (i ≫ π)
  let : IsProjective π := (Vojta.Comparison.projective_iff π).mp (model_projective ℚ 4)
  let : IsProjective (i ≫ π) := IsProjective.comp_isClosedImmersion i π
  have hD : IsClosed D := ProjectiveSpectrum.isClosed_zeroLocus _ _
  have hDne : i ⁻¹' D ≠ Set.univ := by
    intro h
    apply ho
    rintro _ ⟨y, rfl⟩
    exact Or.inl (show y ∈ i ⁻¹' D by rw [h]; trivial)
  obtain ⟨V, f, hf, -⟩ := exists_resolves_projective (i ≫ π) (hD.preimage i.continuous) hDne
  apply five_surface_patch_of_effective i f hf ?_ ε hε
  apply Eff.qEff
  obtain ⟨-, ⟨H, hH⟩, -⟩ := reference_line ℚ 4 (by decide)
  obtain ⟨r⟩ := reference_represents 4 ℚ (by decide) hH
  have hres := (Vojta.Comparison.resolution_iff (hD.preimage i.continuous)).mpr hf
  have htwist := five_resolved_surface i hd ho f hres (referenceO1 ℚ 4)
    ((Vojta.Comparison.lineOf_iso r).mp hH)
  have hpre : (f ≫ i) ⁻¹' D = f ⁻¹' (i ⁻¹' D) := by
    ext y
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]
  simpa only [D, hpre, Category.assoc] using htwist

end AbcDConjecture.Extended
