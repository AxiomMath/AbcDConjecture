/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Hyperplane
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import AbcDConjecture.Geometry.Threshold.BinaryDegree
import AbcDConjecture.Geometry.Threshold.BinaryForms
import AbcDConjecture.Geometry.Threshold.BinaryFunctionField
import AbcDConjecture.Geometry.Threshold.BinaryMarks
import AbcDConjecture.Geometry.Threshold.BinarySchemeImage
import AbcDConjecture.Geometry.Threshold.ExceptionalLocus
import AbcDConjecture.Geometry.Threshold.MarkedLine
import AbcDConjecture.Geometry.Threshold.MarkedLineResolution
import AbcDConjecture.Geometry.Threshold.ModelComparison
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Identities.PowerSumSpan
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.Numerical
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Closure
import Mathlib.Topology.Inseparable
import Mathlib.Topology.KrullDimension

/-! # The binary curve as an attained geometric threshold test -/

open AlgebraicGeometry CategoryTheory MvPolynomial Limits

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

open BinaryCurve

/-- The test contributed by the birational binary parametrization, including the endpoint. -/
public theorem binary_test (k : Type) [Field k] [CharZero k]
    (n : ℕ) (hn : 2 ≤ n) (H : (Proj (homogeneousSubmodule (Fin n) k)).Modules)
    (hH : Vojta.LineOf (referenceDivisor k n) H) :
    let π := projection k n
    let a := Spec.algebraMap k (AlgebraicClosure k)
    let p := pullback.fst π a
    Set.Icc (0 : ℝ) (1 / (2 * (n : ℝ) - 3)) ∈
      Vojta.samples (pullback.snd π a) (p ⁻¹' coordinateBoundary k n)
        ((Scheme.Modules.pullback p).obj H) := by
  classical
  intro π a p
  let K := AlgebraicClosure k
  let P := Proj (homogeneousSubmodule (Fin 2) K)
  let π' := pullback.snd π a
  let D := coordinateBoundary k n
  let DK := coordinateBoundary K n
  let m := 2 * n - 3
  obtain ⟨-, _, _, _, _, _, _, _, hchange⟩ := model k n hn
  obtain ⟨q, sq, hqD, hqB, hqH⟩ := hchange K
  obtain ⟨γ, hγ, hsum, _, hne⟩ := exists_browkin_brzezinski_forms n hn
  let Q := Proj (homogeneousSubmodule (Fin n) K)
  let j : Q ≅ pullback π a := sq.isoPullback
  let g : P ⟶ Q := bbMap K n hn γ hγ hsum
  let : IsIntegral P := polynomial_proj_isIntegral K (Fin 2)
  let : IsProper g := bbMap_proper (K := K) (hn := hn) hγ hsum
  let : IsIntegral g.image := image_integral g
  let f : P ⟶ g.image := g.toImage
  let : IsProper f := image_proper g
  let i : g.image ⟶ pullback π a := g.imageι ≫ j.hom
  let H' := (Scheme.Modules.pullback q).obj H
  have hH' : Vojta.LineOf (referenceDivisor K n) H' := hqH H hH
  have hclosed : IsClosedImmersion i := inferInstance
  have hfg : f ≫ i = g ≫ j.hom := by
    change g.toImage ≫ g.imageι ≫ j.hom = _
    rw [← Category.assoc, g.toImage_imageι]
  have hjp : j.hom ≫ p = q := sq.isoPullback_hom_fst
  have hjπ : j.hom ≫ π' = projection K n := sq.isoPullback_hom_snd
  have hfp : (f ≫ i) ≫ p = g ≫ q := by rw [hfg, Category.assoc, hjp]
  have hπ : f ≫ (i ≫ π') = projection K 2 := by
    rw [← Category.assoc, hfg, Category.assoc, hjπ]
    exact bbMap_over (K := K) (hn := hn) hγ hsum
  have hpoint (x : P) : p (i (f x)) = q (g x) := by
    simpa only [Scheme.Hom.comp_apply] using congrArg (fun u : P ⟶ _ ↦ u x) hfp
  obtain ⟨M, hM, hMc, hMg⟩ := line_marks K
  have hMpre : g ⁻¹' DK = (M : Set P) :=
    (bbMap_preimage_boundary (K := K) (hn := hn) hγ hsum).trans hMg.symm
  have hMpre' : f ⁻¹' (i ⁻¹' (p ⁻¹' D)) = (M : Set P) := by
    change ((f ≫ i) ≫ p) ⁻¹' D = (M : Set P)
    rw [hfp]
    change g ⁻¹' (q ⁻¹' D) = (M : Set P)
    rw [hqD]
    exact hMpre
  let η : P := bbGeneric (K := K)
  have hout : g η ∉ DK ∪ subsumLocus K n := bbGeneric_outside (K := K) (hn := hn) hγ hsum hne
  have hdim : topologicalKrullDim g.image = 1 := by
    apply image_dim g (projectiveLine_dim K).le
    have hnon : M.Nonempty := Finset.card_pos.mp (by rw [hM]; decide)
    obtain ⟨x, hx⟩ := hnon
    have hDK : IsClosed DK := (model K n hn).2.2.2.2.2.1
    have hx' : g x ∈ DK := by
      change x ∈ g ⁻¹' DK
      rw [hMpre]
      exact hx
    exact ⟨x, η, fun h ↦ hout (Or.inl
      (closure_minimal (Set.singleton_subset_iff.mpr hx') hDK h.mem_closure))⟩
  have hT : Vojta.Tested π' (p ⁻¹' D) i := by
    refine ⟨⟨inferInstance, hclosed, ?_⟩, ?_⟩
    · rw [hdim]
      decide
    · intro hbad
      have hbad' : i (f η) ∈ Vojta.exceptionalUnion π' (p ⁻¹' D) := by
        change f η ∈ i ⁻¹' Vojta.exceptionalUnion π' (p ⁻¹' D)
        rw [hbad]
        trivial
      have hb : p (i (f η)) ∈ Vojta.exceptionalLocus π D := by
        change p (i (f η)) ∈ p '' Vojta.exceptionalUnion π' (p ⁻¹' D)
        exact ⟨_, hbad', rfl⟩
      rw [(exception k n hn).2, hpoint] at hb
      apply hout
      change g η ∈ coordinateBoundary K n ∪ subsumLocus K n
      rw [← hqD, ← hqB, ← Set.preimage_union]
      exact hb
  have hbirat : Vojta.Birat f :=
    birat_of_generic_stalk_iso f (bbMap_generates_stalk (K := K) hn hγ hsum)
  obtain ⟨hInt, hSmooth, hProjective, _, hSNC⟩ :=
    projectiveLine_identity_resolution K M hMc
  have hRes : Vojta.Resolution (i ≫ π') (i ⁻¹' (p ⁻¹' D)) f := by
    refine ⟨hInt, ?_, ?_, hbirat, ?_⟩
    · rw [hπ]
      simpa only [Category.id_comp] using hSmooth
    · rw [hπ]
      simpa only [Category.id_comp] using hProjective
    · rw [hMpre']
      have hmark : (𝟙 P : P ⟶ P) ⁻¹' (M : Set P) = M := rfl
      change Vojta.HasSimpleNormalCrossings (.vanishingIdeal
        (.closure ((𝟙 P : P ⟶ P) ⁻¹' (M : Set P)))) at hSNC
      rwa [hmark] at hSNC
  refine ⟨_, i, hT, P, f, hRes, ?_⟩
  let L := (Scheme.Modules.pullback g).obj H'
  let A := Vojta.logCanonicalBundle (projection K 2) (.vanishingIdeal (.closure (M : Set P)))
  have hL : Vojta.IsLine L := Vojta.Comparison.isLine_pull g H' hH'.1
  have hdeg : Vojta.degree L = (m : ℤ) := bb_degree hn hγ hsum hH'
  have hm : 0 < m := by dsimp [m]; omega
  have hdpos : 0 < Vojta.degree L := by rw [hdeg]; exact_mod_cast hm
  have e : L ≅ (Scheme.Modules.pullback (f ≫ i)).obj ((Scheme.Modules.pullback p).obj H) :=
    (Scheme.Modules.pullbackComp g q).app H ≪≫
    eqToIso (congrArg (fun u ↦ (Scheme.Modules.pullback u).obj H) hfp.symm) ≪≫
    ((Scheme.Modules.pullbackComp (f ≫ i) p).app H).symm
  have he : Vojta.slopes A L = Vojta.slopes A ((Scheme.Modules.pullback (f ≫ i)).obj
      ((Scheme.Modules.pullback p).obj H)) := Vojta.Comparison.slopes_congr (Iso.refl A) e
  have hlog : Vojta.logK (i ≫ π') (i ⁻¹' (p ⁻¹' D)) f = A := by
    unfold Vojta.logK A
    rw [hπ, hMpre']
  rw [hlog, ← he, (line_test K M hMc L hL hdpos).2, hdeg, hM]
  have hmR : (m : ℝ) = 2 * (n : ℝ) - 3 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  have hmRpos : (0 : ℝ) < m := by exact_mod_cast hm
  ext t
  change (0 ≤ t ∧ t ≤ 1 / (2 * (n : ℝ) - 3)) ↔ (0 ≤ t ∧ t * ((m : ℤ) : ℝ) ≤ (3 : ℝ) - 2)
  rw [Int.cast_natCast, ← hmR, show (3 : ℝ) - 2 = 1 by norm_num, le_div_iff₀ hmRpos]

end

end AbcDConjecture.Threshold
