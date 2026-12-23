/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
import AbcDConjecture.Transcendence.Geo.Point.Density
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Admissible sets of points

Admissible families include rational points and integral sections. Restricting an integral family
to a closed subscheme uses the schematic closure of its restricted generic fiber.
-/

@[expose] public section

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.Lang

/-- An admissible set consists of rational points. If the boundary is nonempty, all points must
come from integral sections of a single model. Its generic fibre need only map to the complement
of the boundary, not be isomorphic to it. -/
structure Admissible {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) (D : Set X) (P : Set (Spec (.of K) ⟶ X)) : Prop where
  /-- The points lie over the identity of the base field. -/
  rational : ∀ x ∈ P, x ≫ p = 𝟙 _
  /-- Either the boundary is empty or the points are generic values of sections of a common
  finite-type model whose generic fibre maps away from the boundary. -/
  integral : D = ∅ ∨
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra.FiniteType ℤ A)
      (_ : Algebra A K) (_ : IsFractionRing A K)
      (M : Scheme.{0}) (m : M ⟶ Spec (.of A))
      (_ : LocallyOfFiniteType m) (_ : QuasiCompact m)
      (F : Scheme.{0}) (i : F ⟶ M) (v : F ⟶ X),
      IsPullback i (v ≫ p) m (Spec.algebraMap A K) ∧
      (∀ z, v z ∉ D) ∧
      ∀ x ∈ P, ∃ (s : Spec (.of A) ⟶ M) (y : Spec (.of K) ⟶ F),
        s ≫ m = 𝟙 _ ∧ y ≫ i = Spec.algebraMap A K ≫ s ∧ y ≫ v = x

private lemma closure_square {F M T : Scheme.{0}}
    (i : F ⟶ M) [Flat i] [Mono i] [QuasiCompact i]
    (l : T ⟶ F) [IsClosedImmersion l] :
    IsPullback (l ≫ i).toImage l (l ≫ i).imageι i := by
  suffices IsPullback (l ≫ i).toImage l ((l ≫ i).imageι ≫ 𝟙 M) i by simpa
  apply AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isPullback_toImage_of_lift_closed
    (l ≫ i) l (𝟙 M) i (Category.comp_id _)
  let z := pullback.lift (l ≫ i) l (Category.comp_id _)
    (f := 𝟙 M) (g := i)
  have : IsClosedImmersion (z ≫ pullback.snd _ _) := by
    rw [show z ≫ pullback.snd _ _ = l from pullback.lift_snd ..]
    infer_instance
  exact IsClosedImmersion.of_comp z (pullback.snd _ _)

/-- Restricting an admissible set of points to a closed subscheme preserves admissibility. -/
lemma Admissible.restrict {K : Type} [Field K] {X W : Scheme.{0}}
    {p : X ⟶ Spec (.of K)} {D : Set X} {P : Set (Spec (.of K) ⟶ X)}
    (hP : Admissible p D P) (k : W ⟶ X) [IsClosedImmersion k] :
    Admissible (k ≫ p) (k ⁻¹' D) {x | x ≫ k ∈ P} := by
  constructor
  · intro x hx
    rw [← Category.assoc]
    exact hP.rational _ hx
  obtain h | ⟨A, _, _, _, _, M, m, _, _, F, i, v, sq, avoid, lift⟩ := hP.integral
  · left
    rw [h]
    rfl
  right
  let η := Spec.algebraMap A K
  have : IsPreimmersion η := .of_isLocalization (nonZeroDivisors A)
  have : Flat η := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (nonZeroDivisors A)))
  have hinj := IsFractionRing.injective A K
  have : _root_.IsReduced A := isReduced_of_injective (algebraMap A K) hinj
  have : IsDominant η := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap A K))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  have : IsSchemeTheoreticallyDominant η := .of_isDominant η
  have : Mono i := sq.mono_fst_of_mono
  have : Flat i := MorphismProperty.of_isPullback (P := @Flat) sq.flip ‹Flat η›
  have : QuasiCompact i := MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip
    (inferInstanceAs (QuasiCompact η))
  let l := pullback.fst v k
  let v' := pullback.snd v k
  have comm : l ≫ v = v' ≫ k := pullback.condition
  let t := l ≫ i
  refine ⟨A, ‹_›, ‹_›, ‹_›, ‹_›, t.image, t.imageι ≫ m, inferInstance, inferInstance,
    _, t.toImage, v', ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← comm, Category.assoc]
    exact (closure_square i l).paste_vert sq
  · intro z
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ← comm]
    exact avoid (l z)
  · intro x hx
    obtain ⟨s, y, sm, yi, yv⟩ := lift (x ≫ k) hx
    let z := pullback.lift y x yv
    have zl : z ≫ l = y := pullback.lift_fst ..
    obtain ⟨s', hs'⟩ := AbcDConjecture.AlgebraicGeometry.IsSchemeTheoreticallyDominant.exists_lift
      η s (z ≫ t.toImage) t.imageι (by
        rw [Category.assoc, t.toImage_imageι]
        change η ≫ s = z ≫ l ≫ i
        rw [← Category.assoc, zl, yi])
    refine ⟨s', z, by rw [← Category.assoc, hs', sm], ?_, pullback.lift_snd ..⟩
    rw [← cancel_mono t.imageι, Category.assoc, t.toImage_imageι, Category.assoc, hs']
    change z ≫ l ≫ i = _
    rw [← Category.assoc, zl, yi]

end AbcDConjecture.Vojta.Geometry.Lang
