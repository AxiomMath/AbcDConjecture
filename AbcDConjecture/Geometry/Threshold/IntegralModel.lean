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
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.RationalWeights
import AbcDConjecture.Geometry.Threshold.CoordinateHeight
import AbcDConjecture.Geometry.Threshold.CoordinatePoint
import AbcDConjecture.Geometry.Threshold.IntegerRadicalTransport
import AbcDConjecture.Geometry.Threshold.IntegralCount
import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # The geometric height and truncated count of a primitive relation -/

open AlgebraicGeometry CategoryTheory MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra Vojta.FieldOfDefinition.num

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}

private abbrev BottomField := (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))

private abbrev bottomEquiv : BottomField ≃ₐ[ℚ] ℚ :=
  IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)

private local instance : NumberField BottomField :=
  NumberField.of_ringEquiv ℚ BottomField bottomEquiv.symm.toRingEquiv

private theorem bottom_rank : Module.finrank ℚ BottomField = 1 :=
  bottomEquiv.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

private theorem bottom_logDiscr : Vojta.normalizedLogDiscriminant BottomField = 0 := by
  have hd := NumberField.discr_eq_discr_of_ringEquiv BottomField bottomEquiv.toRingEquiv
  simp [Vojta.normalizedLogDiscriminant, NumberField.rootDiscr_def, hd]

private def rationalExtension (r : Vojta.Pt (projection ℚ n) ℚ) :
    Vojta.AlgPt (projection ℚ n) :=
  ⟨Spec.algebraMap ℚ (AlgebraicClosure ℚ) ≫ r.val, by
    rw [Category.assoc, r.property]
    simp [Spec.algebraMap]⟩

private def bottomDescent (r : Vojta.Pt (projection ℚ n) ℚ) :
    Vojta.FieldOfDefinition (rationalExtension r) where
  F := ⊥
  num := inferInstanceAs (NumberField BottomField)
  finite := Module.Finite.of_surjective bottomEquiv.symm.toLinearMap bottomEquiv.symm.surjective
  desc := ⟨Spec.algebraMap ℚ BottomField ≫ r.val, by
    rw [Category.assoc, r.property]
    simp [Spec.algebraMap]⟩
  extends_eq := by
    change Spec.map _ ≫ Spec.algebraMap ℚ BottomField ≫ r.val = _
    rw [← Category.assoc, Spec.algebraMap, ← Spec.map_comp]
    rfl
  minimal _ _ _ := bot_le

private def rationalPoint (a : Fin n → ℚ) (i : Fin n) (hi : a i ≠ 0) :
    Vojta.Pt (projection ℚ n) ℚ :=
  ⟨coordinatePoint (RingHom.id ℚ) a i hi.isUnit,
    coordinatePoint_projection (RingHom.id ℚ) a i hi.isUnit⟩

private theorem rationalBaseChange_closedPoint (K : Type) [Field K] [Algebra ℚ K]
    (r : Vojta.Pt (projection ℚ n) ℚ) :
    (Spec.algebraMap ℚ K ≫ r.val) (IsLocalRing.closedPoint K) =
      r.val (IsLocalRing.closedPoint ℚ) := by
  change r.val ((Spec.algebraMap ℚ K) (IsLocalRing.closedPoint K)) = _
  congr 1
  exact Subsingleton.elim (α := PrimeSpectrum ℚ) _ _

private theorem rationalPoint_minors (x : Fin (n + 1) → ℤ) (i : Fin n)
    (hi : (x i.succ : ℚ) ≠ 0) (j k : Fin n) :
    (rationalPoint (fun l ↦ (x l.succ : ℚ)) i hi).val (IsLocalRing.closedPoint ℚ) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
        {C (x j.succ : ℚ) * X k - C (x k.succ : ℚ) * X j} := by
  have h : (C (x j.succ : ℚ) * X k - C (x k.succ : ℚ) * X j).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X (x j.succ : ℚ) k).sub (isHomogeneous_C_mul_X (x k.succ : ℚ) j)
  change coordinatePoint (RingHom.id ℚ) (fun l ↦ (x l.succ : ℚ)) i hi.isUnit
    (IsLocalRing.closedPoint ℚ) ∈ _
  apply (coordinatePoint_mem_zeroLocus (RingHom.id ℚ) (fun l ↦ (x l.succ : ℚ))
    i hi.isUnit (IsLocalRing.closedPoint ℚ) h Nat.one_pos).mpr
  rw [map_sub, map_mul, map_mul, eval₂Hom_C, eval₂Hom_C, eval₂Hom_X', eval₂Hom_X']
  change (x j.succ : ℚ) * (x k.succ : ℚ) - (x k.succ : ℚ) * (x j.succ : ℚ) ∈ _
  rw [mul_comm (x j.succ : ℚ), sub_self]
  exact Ideal.zero_mem _

private theorem coord_homogeneous' (R : Type) [CommRing R] (j : Fin (n + 1)) :
    (zeroSumCoord R n j).IsHomogeneous 1 := by
  refine Fin.cases ?_ (fun i ↦ isHomogeneous_X R i) j
  exact (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X R i).neg

private theorem eval_coord (φ : R →+* S) (x : Fin (n + 1) → S) (hx : ∑ j, x j = 0)
    (j : Fin (n + 1)) : eval₂Hom φ (fun i ↦ x i.succ) (zeroSumCoord R n j) = x j := by
  refine Fin.cases ?_ (fun i ↦ eval₂_X _ _ _) j
  rw [Fin.sum_univ_succ] at hx
  change eval₂Hom φ _ (-(∑ i : Fin n, X i)) = x 0
  simpa using (neg_eq_of_add_eq_zero_left hx : -(∑ i : Fin n, x i.succ) = x 0)

private theorem eval_coord_prod (φ : R →+* S) (x : Fin (n + 1) → S)
    (hx : ∑ j, x j = 0) :
    eval₂Hom φ (fun i ↦ x i.succ) (∏ j, zeroSumCoord R n j) = ∏ j, x j := by
  simp only [map_prod, eval_coord φ x hx]

private theorem coordinatePoint_mem_boundary (φ : R →+* S) (x : Fin (n + 1) → S)
    (hx : ∑ j, x j = 0) (i : Fin n) (hi : IsUnit (x i.succ)) (s : PrimeSpectrum S) :
    coordinatePoint φ (fun j ↦ x j.succ) i hi s ∈ coordinateBoundary R n ↔
      ∏ j, x j ∈ s.asIdeal := by
  have h := IsHomogeneous.prod Finset.univ (zeroSumCoord R n) (fun _ ↦ 1)
    (fun j _ ↦ coord_homogeneous' R j)
  have hh : (∏ j, zeroSumCoord R n j).IsHomogeneous (n + 1) := by simpa using h
  unfold coordinateBoundary
  have hL := coordinatePoint_mem_zeroLocus φ (fun j ↦ x j.succ) i hi s hh (Nat.succ_pos n)
  exact hL.trans (Iff.of_eq (congrArg (fun v : S ↦ v ∈ s.asIdeal) (eval_coord_prod φ x hx)))

private theorem rationalPoint_loci (x : Fin (n + 1) → ℤ)
    (hx : IsPrimitiveRelation Finset.univ x) (hb : NoVanishingSubsum Finset.univ x) (i : Fin n)
    (hi : (x i.succ : ℚ) ≠ 0) :
    let p := rationalExtension (rationalPoint (fun j ↦ (x j.succ : ℚ)) i hi)
    (∀ j k : Fin n, p.val (IsLocalRing.closedPoint _) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
        {C (x j.succ : ℚ) * X k - C (x k.succ : ℚ) * X j}) ∧
    p.val (IsLocalRing.closedPoint _) ∉ coordinateBoundary ℚ n ∪ subsumLocus ℚ n := by
  let r := rationalPoint (fun j ↦ (x j.succ : ℚ)) i hi
  have hp : (rationalExtension r).val (IsLocalRing.closedPoint _) =
      r.val (IsLocalRing.closedPoint ℚ) := rationalBaseChange_closedPoint (AlgebraicClosure ℚ) r
  have hsum : ∑ j, (x j : ℚ) = 0 := by exact_mod_cast hx.2.1
  have hbot : (IsLocalRing.closedPoint ℚ).asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  dsimp only
  change (∀ j k : Fin n, (rationalExtension r).val _ ∈ _) ∧
      (rationalExtension r).val _ ∉ _
  rw [hp]
  refine ⟨rationalPoint_minors x i hi, ?_⟩
  change coordinatePoint (RingHom.id ℚ) (fun j ↦ (x j.succ : ℚ)) i hi.isUnit
    (IsLocalRing.closedPoint ℚ) ∉ _
  rintro (hD | ⟨I, hI, hI', hB⟩)
  · have he := (coordinatePoint_mem_boundary (RingHom.id ℚ) _ hsum i hi.isUnit _).mp hD
    rw [hbot, Ideal.mem_bot] at he
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp he
    exact hx.1 j (Finset.mem_univ j) (by exact_mod_cast hj)
  · have h := IsHomogeneous.sum I (zeroSumCoord ℚ n) 1 (fun j _ ↦ coord_homogeneous' ℚ j)
    have he := (coordinatePoint_mem_zeroLocus (RingHom.id ℚ) _ i hi.isUnit _ h Nat.one_pos).mp hB
    simp only [map_sum, eval_coord _ _ hsum, hbot, Ideal.mem_bot] at he
    apply hb I (Finset.card_pos.mp (by omega))
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by simp [heq] at hI'⟩)
    exact_mod_cast he

/-- The proper integral model and the maximum metric realize the radical and the logarithm
of the maximum absolute coordinate for primitive tuples. -/
public theorem integral_model (n : ℕ) (hn : 2 ≤ n)
    (H : (Proj (homogeneousSubmodule (Fin n) ℚ)).Modules)
    (hH : Vojta.LineOf (referenceDivisor ℚ n) H) :
    let π := projection ℚ n
    ∃ (M : Vojta.CountingModel π) (h : Vojta.AlgPt π → ℝ), Vojta.Weil H h ∧
      ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x → NoVanishingSubsum Finset.univ x →
        ∃ (p : Vojta.AlgPt π) (P : Vojta.FieldOfDefinition p),
          (∀ i j : Fin n, p.val (IsLocalRing.closedPoint _) ∈
            ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
              {C (x i.succ : ℚ) * X j - C (x j.succ : ℚ) * X i}) ∧
          p.val (IsLocalRing.closedPoint _) ∉ coordinateBoundary ℚ n ∪ subsumLocus ℚ n ∧
          Module.finrank ℚ P.F = 1 ∧ Vojta.normalizedLogDiscriminant P.F = 0 ∧
          h p = Real.log (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ∧
          Vojta.count M (coordinateBoundary ℚ n) P.desc =
            Real.log ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) := by
  obtain ⟨M, _, hM⟩ := integral_count n hn
  obtain ⟨h, hWeil, hheight⟩ := coordinate_height n hn H hH
  refine ⟨M, h, hWeil, fun x hx hb ↦ ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  have hi : (x i.succ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hx.1 _ (Finset.mem_univ _))
  let r := rationalPoint (fun j ↦ (x j.succ : ℚ)) i hi
  let p := rationalExtension r
  let P := bottomDescent r
  obtain ⟨hmin, hoff⟩ := rationalPoint_loci x hx hb i hi
  have hdesc (j k : Fin n) : P.desc.val (IsLocalRing.closedPoint P.F) ∈
      ProjectiveSpectrum.zeroLocus (homogeneousSubmodule (Fin n) ℚ)
        {C (x j.succ : ℚ) * X k - C (x k.succ : ℚ) * X j} := by
    change (Spec.algebraMap ℚ BottomField ≫ r.val) (IsLocalRing.closedPoint BottomField) ∈ _
    rw [rationalBaseChange_closedPoint]
    exact rationalPoint_minors x i hi j k
  refine ⟨p, P, hmin, hoff, bottom_rank, bottom_logDiscr, hheight x hx p hmin, ?_⟩
  calc
    Vojta.count M (coordinateBoundary ℚ n) P.desc =
        Vojta.Unbounded.radical (fun j ↦ (x j : BottomField)) := hM P.F x hx P.desc hdesc
    _ = Vojta.Unbounded.radical (fun j ↦ (x j : ℚ)) :=
      radical_intCast_congr bottomEquiv x hx.2.2
    _ = _ := Vojta.Unbounded.radical_intCast_eq_log_radical x (fun j ↦ hx.1 j (Finset.mem_univ j))
      hx.2.2

end

end AbcDConjecture.Threshold
