/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
import AbcDConjecture.Geometry.Plane.Surface
import AbcDConjecture.Geometry.Plane.SurfaceCharts
import AbcDConjecture.Geometry.Plane.SurfaceException
import AbcDConjecture.Geometry.Plane.SurfaceGeneralType
import AbcDConjecture.Geometry.Plane.SurfaceSmooth
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.GeneralTypeIso
import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.StrongBombieriLang
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Operations
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.SetNotation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Basic

/-! # Rational points on signed Fermat surfaces in fixed degree -/

public section

open scoped BigOperators

namespace AbcDConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Plane Transcendence Vojta MvPolynomial

private theorem exceptionalUnion_iso_empty {K L : Type} [Field K] [Field L]
    {X Y : Scheme.{0}} (π : X ⟶ Spec (.of K)) (ρ : Y ⟶ Spec (.of L)) (e : L ≃+* K)
    (I : X ≅ Y) (hI : I.hom ≫ ρ = π ≫ Spec.map (CommRingCat.ofHom e.toRingHom))
    {y : Y} (hy : y ∈ exceptionalUnion ρ ∅) : I.inv y ∈ exceptionalUnion π ∅ := by
  rcases hy with hy | ⟨W, j, ⟨hint, hclosed, hdim⟩, hne, hnt, w, rfl⟩
  · exact hy.elim
  · right
    refine ⟨W, j ≫ I.inv, ⟨hint, inferInstance, hdim⟩, ?_, ?_, ⟨w, rfl⟩⟩
    · simpa only [Set.preimage_empty] using hne
    · intro ht
      apply hnt
      have hg := Vojta.generalType_spec_iso ((j ≫ I.inv) ≫ π) e ∅
        (by simpa only [Set.preimage_empty] using ht)
      rw [Category.assoc, Category.assoc, ← hI] at hg
      simpa only [Iso.inv_hom_id_assoc, Set.preimage_empty] using hg

/-- Proposition 8.1.
For a fixed exponent `k ≥ 9`, the non-diagonal rational projective points are finite.
The equation and noncancellation conditions are homogeneous, so they can be tested on
any representative. Individual coordinates are allowed to be zero. -/
theorem finite_nondiagonal_signedFermatPoints
    (k : ℕ) (hk : 9 ≤ k) (e : Fin 4 → ℤˣ) :
    {p : Projectivization ℚ (Fin 4 → ℚ) |
      ∃ (x : Fin 4 → ℚ) (hx : x ≠ 0), Projectivization.mk ℚ x hx = p ∧
        let u : Fin 4 → ℚ := fun i ↦ ((e i : ℤ) : ℚ) * x i ^ k
        (∑ i, u i) = 0 ∧ ∀ i j, i ≠ j → u i + u j ≠ 0}.Finite := by
  let a (i : Fin 4) := Units.map (Int.castRingHom ℚ).toMonoidHom (e i)
  let π := signedSurfaceToSpec k a
  have hk0 : 0 < k := by omega
  obtain ⟨_, hp, hi, _⟩ := surface_smooth k hk0 a
  have hpair : Pair π ∅ := surface_general_type k (by omega) a
  have hne : (∅ : Set (signedSurface k a)) ≠ Set.univ := by
    have : Surjective π := inferInstance
    obtain ⟨x, _⟩ := π.surjective (IsLocalRing.closedPoint ℚ)
    exact @Set.empty_ne_univ _ ⟨x⟩
  obtain ⟨_, _, hcharts⟩ := surface_charts k hk0 a
  obtain ⟨⟨g, hg, hzeros, _⟩, _⟩ := hcharts qbar
  obtain ⟨_, pts, htest⟩ := hcharts ℚ
  let E : AlgebraicClosure ℚ ≃ₐ[ℚ] qbar := IsAlgClosure.equiv _ _ _
  let b := Spec.map (CommRingCat.ofHom E.toRingEquiv.toRingHom)
  let β := Spec.algebraMap ℚ (AlgebraicClosure ℚ)
  let a₁ := fun i ↦ Units.map (algebraMap ℚ qbar).toMonoidHom (a i)
  let π₁ := signedSurfaceToSpec k a₁
  have hb : b ≫ β = Spec.algebraMap ℚ qbar := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (fun r ↦ E.commutes r))
  have : IsIso (CommRingCat.ofHom E.toRingEquiv.toRingHom) := by
    change IsIso E.toRingEquiv.toCommRingCatIso.hom
    infer_instance
  have : IsIso b := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom E.toRingEquiv.toRingHom)))
  have hb' : IsPullback (Spec.algebraMap ℚ qbar) b (𝟙 _) β :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, hb]⟩
  have hpull : IsPullback g (π₁ ≫ b) π β := by
    simpa only [Category.comp_id] using hg.paste_vert hb'
  let I := hpull.isoPullback
  have hI : I.hom ≫ pullback.snd π β = π₁ ≫ b := hpull.isoPullback_hom_snd
  have hcoeff (i : Fin 4) : (a₁ i : qbar) = (e i : ℤ) := by
    change algebraMap ℚ qbar ((e i : ℤ) : ℚ) = _
    exact map_intCast _ _
  have ha₁ : a₁ = fun i ↦ Units.map (Int.castRingHom qbar).toMonoidHom (e i) := by
    funext i
    exact Units.ext (hcoeff i)
  have hexc : exceptionalUnion π₁ ∅ ⊆
      ⋃ (i : Fin 4) (j : Fin 4) (_ : i < j), surfaceZeroLocus k a₁
        (C (a₁ i : qbar) * X i ^ k + C (a₁ j : qbar) * X j ^ k) := by
    dsimp only [π₁]
    rw [ha₁]
    exact surface_exception k hk e
  let f (i j : Fin 4) : MvPolynomial (Fin 4) ℚ := C (a i : ℚ) * X i ^ k + C (a j : ℚ) * X j ^ k
  have hf (i j : Fin 4) : (f i j).IsHomogeneous k :=
    (isHomogeneous_C_mul_X_pow _ _ _).add (isHomogeneous_C_mul_X_pow _ _ _)
  -- A geometric cancellation descends because the pair polynomial is defined over ℚ.
  have hbad {x : signedSurface k a} (hx : x ∈ exceptionalLocus π ∅) :
      ∃ i j : Fin 4, i < j ∧ x ∈ surfaceZeroLocus k a (f i j) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : y ∈ exceptionalUnion (pullback.snd π β) ∅ := by
      simpa only [Set.preimage_empty] using hy
    have hz := hexc (exceptionalUnion_iso_empty π₁ (pullback.snd π β) E.toRingEquiv I hI hy')
    simp only [Set.mem_iUnion] at hz
    obtain ⟨i, j, hij, hz⟩ := hz
    have hz' : I.inv y ∈ surfaceZeroLocus k a₁ ((f i j).map (algebraMap ℚ qbar)) := by
      simpa [f, a₁] using hz
    rw [← hzeros (f i j) k (hf i j)] at hz'
    refine ⟨i, j, hij, ?_⟩
    change (I.inv ≫ g) y ∈ surfaceZeroLocus k a (f i j) at hz'
    rwa [hpull.isoPullback_inv_fst] at hz'
  have hfinite := (strong_bombieri_lang.1 (IntermediateField.fg_top ℚ ℚ) π hp ∅ isClosed_empty
    hne hpair (K' := ℚ) (IntermediateField.fg_top ℚ ℚ)).1 rfl
  have hfinitePt : {p : Pt π ℚ | Set.range p.val ⊆ (exceptionalLocus π ∅)ᶜ}.Finite := by
    apply (hfinite.preimage Subtype.val_injective.injOn).subset
    intro p hp'
    exact ⟨p.property, hp'⟩
  apply (hfinitePt.image fun p ↦ (pts p).val).subset
  rintro _ ⟨x, hx, rfl, hsum, hno⟩
  let p := pts.symm ⟨Projectivization.mk ℚ x hx, x, hx, rfl, by simpa [a] using hsum⟩
  have hp' : Projectivization.mk ℚ x hx = (pts p).val := by simp [p]
  refine ⟨p, ?_, hp'.symm⟩
  rintro _ ⟨t, rfl⟩ ht
  obtain ⟨i, j, hij, hz⟩ := hbad ht
  have hmem : Set.range p.val ⊆ surfaceZeroLocus k a (f i j) := by
    rintro _ ⟨t', rfl⟩
    rwa [Subsingleton.elim t' t]
  have hzero := ((htest p x hx hp').1 (f i j) k (hf i j)).mp hmem
  exact hno i j hij.ne (by simpa [f, a] using hzero)

end AbcDConjecture
