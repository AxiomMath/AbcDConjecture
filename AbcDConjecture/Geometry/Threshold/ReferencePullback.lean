/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Vojta.Comparison.CartierLine
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Scalar change of the Cartier hyperplane and its divisor line -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization

noncomputable section

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

/-- In a chart, eliminate the variable `j` using the equation `1 + ∑ i, X i = 0`. -/
private def sumQuotientEquiv (k ι : Type) [CommRing k] [Fintype ι] (j : ι) :
    (MvPolynomial ι k ⧸ Ideal.span ({1 + ∑ i : ι, X i} : Set (MvPolynomial ι k))) ≃ₐ[k]
      MvPolynomial {i : ι // i ≠ j} k := by
  classical
  let τ := {i : ι // i ≠ j}
  let d : ι ≃ Option τ := (Equiv.optionSubtypeNe j).symm
  let e := (renameEquiv k d).trans (optionEquivLeft k τ)
  let c : MvPolynomial τ k := -(1 + ∑ i : τ, X i)
  have he : e (1 + ∑ i : ι, X i) = Polynomial.X - Polynomial.C c := by
    have hsum : (∑ i : ι, X (R := k) i) = ∑ i : Option τ, X (R := k) (d.symm i) :=
      (Fintype.sum_equiv d.symm _ _ (fun _ ↦ rfl)).symm
    rw [hsum, map_add, map_one, map_sum, Fintype.sum_option]
    simp [e, c, sub_eq_add_neg, add_left_comm, add_comm, ← map_sum]
  refine (Ideal.quotientEquivAlg _ _ e ?_).trans
    ((Polynomial.quotientSpanXSubCAlgEquiv c).restrictScalars k)
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {Polynomial.X - Polynomial.C c} = Ideal.span {e (1 + ∑ i : ι, X i)}
  rw [he]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Reducedness after extending scalars on an affine-space chart. -/
private lemma isReduced_pullback_polynomial (k K ι : Type) [Field k] [Field K] [Algebra k K]
    {X : Scheme} (p : X ⟶ Spec (.of k))
    (e : Spec (.of (MvPolynomial ι k)) ≅ X)
    (he : e.hom ≫ p = Spec.algebraMap k (MvPolynomial ι k)) :
    IsReduced (pullback p (Spec.algebraMap k K)) := by
  let h := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k (MvPolynomial ι k) K (MvPolynomial ι K))
  have h' := h.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (fst' := Spec.algebraMap (MvPolynomial ι k) (MvPolynomial ι K) ≫ e.hom)
    (snd' := Spec.algebraMap K (MvPolynomial ι K)) (f' := p) (g' := Spec.algebraMap k K)
    (by simp only [Iso.refl_hom, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    ((Category.comp_id _).trans he.symm) (by rfl)
  exact isReduced_of_isOpenImmersion h'.isoPullback.inv

/-- Reduced closed subschemes recover their defining ideals from their supports. -/
private lemma eq_vanishingIdeal_support_of_isReduced {Y : Scheme} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] : I = .vanishingIdeal I.support := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal, eq_comm, Ideal.radical_eq_iff,
    Ideal.isRadical_iff_quotient_reduced]
  let e := (I.subschemeObjIso U).commRingCatIsoToRingEquiv.symm
  exact isReduced_of_injective e e.injective

/-- The standard affine charts on the hyperplane are affine spaces over the coefficient field. -/
private lemma reference_chart_over (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    let I := referenceDivisor k n
    ∃ (ι : Type) (e : Spec (.of (MvPolynomial ι k)) ≅ I.glueDataObj (referenceChart k n i)),
      e.hom ≫ I.subschemeCover.f (referenceChart k n i) ≫ I.subschemeι ≫ projection k n =
        Spec.algebraMap k (MvPolynomial ι k) := by
  classical
  intro I
  let A := homogeneousSubmodule (Fin n) k
  let U := referenceChart k n i
  let V := Proj.basicOpen A (X i)
  have hi : X i ∈ A 1 := isHomogeneous_X k i
  have hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen A _ hi Nat.one_pos
  let ι := {j : Fin n // j ≠ i}
  obtain ⟨e₀, hC, hX⟩ := projective_chart k (Fin n) i
  let E := Proj.basicOpenIsoAway A (X i) hi Nat.one_pos
  let d : MvPolynomial ι k ≃+* Γ(Proj A, U) := e₀.trans E.commRingCatIsoToRingEquiv
  let c : k →+* Γ(Proj A, U) := (d : MvPolynomial ι k →+* _).comp C
  let cV : k →+* Γ(Proj A, V) := c
  have hι : Spec.map E.inv ≫ hV.fromSpec = Proj.awayι A (X i) hi Nat.one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.eq_inv_comp]
    change (V.toSpecΓ ≫ Spec.map E.hom) ≫ Spec.map E.inv ≫ hV.fromSpec = V.ι
    rw [Category.assoc, ← Spec.map_comp_assoc, E.inv_hom_id, Spec.map_id,
      Category.id_comp, IsAffineOpen.toSpecΓ_fromSpec]
  have hbase : hV.fromSpec ≫ projection k n = Spec.map (CommRingCat.ofHom cV) := by
    rw [← cancel_epi (Spec.map E.inv), ← Category.assoc, hι, projection,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext r : 1
    change algebraMap (A 0) (Away A (X i)) (algebraMap k (A 0) r) =
      E.commRingCatIsoToRingEquiv.symm (E.commRingCatIsoToRingEquiv (e₀ (C r)))
    rw [RingEquiv.symm_apply_apply, hC]
  let : Algebra k Γ(Proj A, U) := c.toAlgebra
  let dₐ : MvPolynomial ι k ≃ₐ[k] Γ(Proj A, U) := { d with commutes' := fun _ ↦ rfl }
  let B : Ideal (MvPolynomial ι k) := Ideal.span {1 + ∑ j : ι, X j}
  have hd : I.ideal U = B.map (dₐ : MvPolynomial ι k →+* _) := by
    rw [referenceDivisor_ideal_chart (k := k) (n := n) hn i, Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {d (1 + ∑ j : ι, X j)}
    rw [← Ideal.span_singleton_neg (d (1 + ∑ j : ι, X j)), ← map_neg,
      referenceEquation_polynomial k n i d]
    intro j
    exact congrArg (fun z ↦ Proj.awayToSection A (X i) z) (hX j)
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  let t : ι := ⟨j, hj⟩
  let D := (Ideal.quotientEquivAlg B _ dₐ hd).symm.trans (sumQuotientEquiv k ι t)
  let e : Spec (.of (MvPolynomial {l : ι // l ≠ t} k)) ≅ I.glueDataObj U :=
    Scheme.Spec.mapIso D.toRingEquiv.toCommRingCatIso.op
  refine ⟨_, e, ?_⟩
  let q := CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))
  have hchart : I.subschemeCover.f U ≫ I.subschemeι = Spec.map q ≫ hV.fromSpec :=
    (I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)
  calc
    _ = e.hom ≫ (I.subschemeCover.f U ≫ I.subschemeι) ≫ projection k n :=
      congrArg (e.hom ≫ ·) (Category.assoc (I.subschemeCover.f U) I.subschemeι _).symm
    _ = e.hom ≫ (Spec.map q ≫ hV.fromSpec) ≫ projection k n :=
      congrArg (fun f : I.glueDataObj U ⟶ Proj A ↦ e.hom ≫ f ≫ projection k n) hchart
    _ = _ := by
      have hcomp : (Spec.map q ≫ hV.fromSpec) ≫ projection k n =
          Spec.map q ≫ Spec.map (CommRingCat.ofHom c) :=
        (Category.assoc (Spec.map q) hV.fromSpec (projection k n)).trans
          (congrArg (Spec.map q ≫ ·) hbase)
      refine (congrArg (Spec.map (CommRingCat.ofHom D.toRingHom) ≫ ·) hcomp).trans ?_
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext r : 1
      exact D.commutes r

/-- The hyperplane subscheme is geometrically reduced, by its polynomial quotient charts. -/
private lemma reference_geometricallyReduced (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n) :
    GeometricallyReduced ((referenceDivisor k n).subschemeι ≫ projection k n) := by
  classical
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let I := referenceDivisor k n
  let U := referenceChart k n
  let 𝒰 : I.subscheme.AffineOpenCover :=
    { I₀ := Fin n
      X := fun i ↦ I.subschemeCover.X (U i)
      f := fun i ↦ I.subschemeCover.f (U i)
      idx := fun x ↦ (exists_mem_referenceChart k n (I.subschemeι x)).choose
      map_prop := fun i ↦ I.subschemeCover.map_prop (U i)
      covers := fun x ↦ by
        let i := (exists_mem_referenceChart k n (I.subschemeι x)).choose
        have : IsOpenImmersion (I.subschemeCover.f (U i)) := I.subschemeCover.map_prop _
        change x ∈ Set.range (I.subschemeCover.f (U i))
        rw [← Scheme.Hom.coe_opensRange, Scheme.IdealSheafData.opensRange_subschemeCover_map]
        exact (exists_mem_referenceChart k n (I.subschemeι x)).choose_spec }
  let p := I.subschemeι ≫ projection k n
  let a := Spec.algebraMap k K
  refine (IsReduced.iff_of_openCover _ (𝒰.openCover.pullbackCoverOfLeft p a)).mpr (fun i ↦ ?_)
  change IsReduced (pullback (I.subschemeCover.f (U i) ≫ p) a)
  obtain ⟨ι, e, he⟩ := reference_chart_over k n hn i
  exact isReduced_pullback_polynomial k K ι _ e he

/-- The scalar extension has the reduced scheme structure and carries the pulled-back line. -/
public theorem reference_pullback
    {k K : Type} [Field k] [Field K] [Algebra k K] (n : ℕ) (hn : 2 ≤ n)
    (q : Proj (homogeneousSubmodule (Fin n) K) ⟶ Proj (homogeneousSubmodule (Fin n) k))
    (sq : IsPullback q (projection K n) (projection k n) (Spec.algebraMap k K))
    (hs : q ⁻¹' ((referenceDivisor k n).support : Set _) = (referenceDivisor K n).support) :
    (referenceDivisor k n).comap q = referenceDivisor K n ∧
      ∀ H, Vojta.LineOf (referenceDivisor k n) H →
        Vojta.LineOf (referenceDivisor K n) ((Scheme.Modules.pullback q).obj H) := by
  let I := referenceDivisor k n
  let J := I.comap q
  let φ := Scheme.IdealSheafData.subschemeMap J I q (I.le_map_comap q)
  have hp : IsPullback J.subschemeι φ q I.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (by simp [φ]) (by simp [J])
  have : IsReduced J.subscheme :=
    (reference_geometricallyReduced k n hn).geometrically_isReduced _ _ _ (hp.flip.paste_vert sq)
  have hs' : (J.support : Set (Proj (homogeneousSubmodule (Fin n) K))) =
      ((referenceDivisor K n).support : Set (Proj (homogeneousSubmodule (Fin n) K))) := by
    simpa only [J, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
      using hs
  have heq : J = referenceDivisor K n := by
    rw [eq_vanishingIdeal_support_of_isReduced J]
    unfold referenceDivisor
    congr 1
    apply SetLike.coe_injective
    simpa only [referenceDivisor, Scheme.IdealSheafData.coe_support_vanishingIdeal] using hs'
  refine ⟨heq, ?_⟩
  have : Flat q := MorphismProperty.of_isPullback sq.flip
    (inferInstance : Flat (Spec.algebraMap k K))
  intro H hH
  rw [← heq]
  exact Vojta.Comparison.lineOf_pull q hH

end AbcDConjecture.Threshold
