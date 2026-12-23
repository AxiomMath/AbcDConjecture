/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Lang.CurveDegree
import AbcDConjecture.Vojta.Geometry.Marking.CurveCone
import AbcDConjecture.Vojta.Geometry.Marking.CurveCrossings
import AbcDConjecture.Vojta.Geometry.Numerical.CurveFacts
import AbcDConjecture.Vojta.Geometry.OpenHeight.Bound
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Topology.KrullDimension

/-!
# Uniform geometric degree of sections

A section of a separated morphism is closed, also on the geometric fibre. If its image
is not contained in the exceptional locus, the identity resolution of the geometric curve
therefore contributes a slope sample. The geometric inverse boundaries are determined by
subsets of a fixed finite set on the base curve; only those subsets need to be counted.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open Scheme.Modules (pullbackComp pullbackCongr)

namespace AbcDConjecture.Vojta.Geometry.Mark

variable {k : Type} [Field k] {C Z : Scheme.{0}}

local notation "a" => Spec.algebraMap k (AlgebraicClosure k)

/-- A nonempty scheme smooth of constant relative dimension one over a field has
Krull dimension one. -/
public lemma dim_of_smooth_curve (p : C ⟶ Spec (.of k)) [Nonempty C]
    [SmoothOfRelativeDimension 1 p] : topologicalKrullDim C = 1 := by
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have h := (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 p)).2
  rw [AbcDConjecture.AlgebraicGeometry.Scheme.Hom.dim_eq_iSup_rdim p]
  simp only [h, Nat.cast_one, ciSup_const]

/-- Sections off the exceptional locus with boundary contact confined to a fixed finite subset of
the base curve have uniformly bounded pullback degree. The bound uses the geometric slope
threshold of the marked total space. The degree is computed on the base change to the algebraic
closure, as in `Lang.geomDegree`. -/
public theorem uniform_section_degree (c : C ⟶ Spec (.of k)) [GeometricallyIntegral c]
    [SmoothOfRelativeDimension 1 c] (hc : Projective c)
    (π : Z ⟶ C) [IsSeparated π] {D : Set Z} (hD : IsClosed D) (H : Z.Modules)
    (hτ : 0 < slopeThreshold (π ≫ c) D H) {S : Set C} (hS : S.Finite) :
    ∃ N : ℤ, ∀ f : C ⟶ Z, f ≫ π = 𝟙 C → f ⁻¹' D ⊆ S →
      f ⁻¹' exceptionalLocus (π ≫ c) D ≠ Set.univ →
      degree ((Scheme.Modules.pullback (pullback.fst c a)).obj
        ((Scheme.Modules.pullback f).obj H)) ≤ N := by
  let p := pullback.fst (π ≫ c) a
  let q := pullback.snd (π ≫ c) a
  let u := pullback.fst c a
  let v := pullback.snd c a
  let D' : Set ↥(pullback (π ≫ c) a) := p ⁻¹' D
  let H' := (Scheme.Modules.pullback p).obj H
  let τ := slopeThreshold (π ≫ c) D H
  have : IsProjective c := (Comparison.projective_iff c).mp hc
  have : IsIntegral (pullback c a) := GeometricallyIntegral.isIntegral_of_subsingleton v
  have hd := dim_of_smooth_curve v
  have facts := Numerical.curveFacts v hd
  have : Surjective (Spec.algebraMap k (AlgebraicClosure k)) :=
    ⟨Function.surjective_to_subsingleton _⟩
  have hu : Function.Surjective u := u.surjective
  obtain ⟨B, hB⟩ := (hS.powerset.image fun T =>
    degree (logK v (u ⁻¹' T) (𝟙 _))).bddAbove
  refine ⟨⌈max (B : ℝ) 0 / τ⌉, ?_⟩
  intro f hf hfS hfE
  change Lang.geomDegree c ((Scheme.Modules.pullback f).obj H) ≤ _
  have hfbase : f ≫ π ≫ c = c := by rw [← Category.assoc, hf, Category.id_comp]
  let i := pullback.lift (u ≫ f) v (by rw [Category.assoc, hfbase]; exact pullback.condition)
  have hip : i ≫ p = u ≫ f := pullback.lift_fst ..
  have hiq : i ≫ q = v := pullback.lift_snd ..
  have hsq : IsPullback i u p f := by
    refine IsPullback.of_right ?_ hip (IsPullback.of_hasPullback (π ≫ c) a).flip
    rw [hiq, hfbase]
    exact (IsPullback.of_hasPullback c a).flip
  have : IsClosedImmersion (f ≫ π) := by rw [hf]; infer_instance
  have hic : IsClosedImmersion i := MorphismProperty.of_isPullback hsq.flip
    (IsClosedImmersion.of_comp f π)
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hfE
  obtain ⟨y, rfl⟩ := hu x
  have hy : i y ∉ exceptionalUnion q D' := by
    intro h
    apply hx
    change f (u y) ∈ p '' exceptionalUnion q D'
    exact ⟨i y, h, congrArg (fun g : pullback c a ⟶ Z => g y) hip⟩
  have hi : Tested q D' i :=
    ⟨⟨inferInstance, hic, hd.symm ▸ zero_lt_one⟩, Set.nonempty_compl.mp ⟨y, hy⟩⟩
  have hpre : i ⁻¹' D' = u ⁻¹' (f ⁻¹' D) := by
    ext z
    change (i ≫ p) z ∈ D ↔ (u ≫ f) z ∈ D
    rw [hip]
  have hne : i ⁻¹' D' ≠ Set.univ := Set.nonempty_compl.mp
    ⟨y, fun hy' => hy (Or.inl hy')⟩
  have : Smooth v := SmoothOfRelativeDimension.smooth 1 v
  have hres : Resolution (i ≫ q) (i ⁻¹' D') (𝟙 _) := by
    rw [hiq]
    exact curve_resolution_id v ((Comparison.projective_iff v).mpr inferInstance) hd
      ((hD.preimage p.continuous).preimage i.continuous) hne
  let L := logK (i ≫ q) (i ⁻¹' D') (𝟙 _)
  let M := (Scheme.Modules.pullback (𝟙 _ ≫ i)).obj H'
  let T := slopes L M
  have hT : T ∈ samples q D' H' := ⟨_, i, hi, _, 𝟙 _, hres, rfl⟩
  have ht : sSup T ∈ T := OpenHeight.sample_sup_mem_of_pos q D' H' hτ hT
  have hst : τ ≤ sSup T :=
    (OpenHeight.genuine_extrema_of_pos q D' H' hτ).1.1 (Set.mem_image_of_mem sSup hT)
  have hdeg := degree_le_of_slope hd facts ht
  have hL : degree L ≤ B := by
    change degree (logK (i ≫ q) (i ⁻¹' D') (𝟙 _)) ≤ B
    rw [hiq, hpre]
    exact hB ⟨f ⁻¹' D, hfS, rfl⟩
  have hM : degree M = Lang.geomDegree c ((Scheme.Modules.pullback f).obj H) := by
    unfold M H' Lang.geomDegree
    rw [Category.id_comp]
    apply Comparison.degree_iso
    exact (pullbackComp i p).app H ≪≫ (pullbackCongr hip).app H ≪≫
      (pullbackComp u f).symm.app H
  rw [← hM]
  have hbound : (degree M : ℝ) ≤ max (B : ℝ) 0 / τ := by
    by_cases hm : 0 ≤ (degree M : ℝ)
    · apply (le_div_iff₀ hτ).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hst hm).trans
        (hdeg.trans ((Int.cast_le.mpr hL).trans (le_max_left _ _)))
    · exact (le_of_not_ge hm).trans (div_nonneg (le_max_right _ _) hτ.le)
  exact Int.cast_le.mp (hbound.trans (Int.le_ceil _))

end AbcDConjecture.Vojta.Geometry.Mark
