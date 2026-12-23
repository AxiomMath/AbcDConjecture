/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Lang.AdmissibleSets
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Geometry.Lang.IntegralSections
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

/-! # Recovering finiteness of rational points and integral sections

An admissible-set bound on the base-changed variety controls both sets in strong
Bombieri–Lang. In the integral case different sections give different rational points:
this is where separatedness of the chosen integral model enters.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.Lang

variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Scheme.{0}} (π : X ⟶ Spec (.of K))

/-- Pass from admissible sets over `L` to the rational points and integral sections over `K`
specified by a base extension. Here `G` is an arbitrary allowed locus downstairs. -/
public theorem finite_points_and_sections {D G : Set X} (hD : IsClosed D)
    (fin : let a := Spec.algebraMap K L
      ∀ P, Admissible (pullback.snd π a) (pullback.fst π a ⁻¹' D) P →
        (∀ x ∈ P, Set.range (x ≫ pullback.fst π a) ⊆ G) → P.Finite) :
    let a := Spec.algebraMap K L
    (D = ∅ → Set.Finite {x : Spec (.of L) ⟶ X | x ≫ π = a ∧ Set.range x ⊆ G}) ∧
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A L] [IsFractionRing A L]
      {M : Scheme.{0}} (m : M ⟶ Spec (.of A)) [IsSeparated m] [LocallyOfFiniteType m]
      [QuasiCompact m], let η := Spec.algebraMap A L
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m η ≅ pullback (W.ι ≫ π) a),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : SplitEpi m | Set.range (sectionBC s η ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ G}
    := by
  intro a
  let p := pullback.snd π a
  let q := pullback.fst π a
  have sq : IsPullback q p π a := .of_hasPullback ..
  constructor
  · intro hd
    let P := {x : Spec (.of L) ⟶ pullback π a | x ≫ p = 𝟙 _ ∧ Set.range (x ≫ q) ⊆ G}
    have hP : Admissible p (q ⁻¹' D) P :=
      ⟨fun _ hx => hx.1, .inl (by rw [hd, Set.preimage_empty])⟩
    refine ((fin P hP (fun _ hx => hx.2)).image (· ≫ q)).subset ?_
    rintro x ⟨hx, hg⟩
    let z := sq.lift x (𝟙 _) (by rw [hx, Category.id_comp])
    have hz : z ≫ q = x := sq.lift_fst ..
    exact ⟨z, ⟨sq.lift_snd .., hz.symm ▸ hg⟩, hz⟩
  · intro A _ _ _ _ M m _ _ _ η W e he
    obtain ⟨v, hv, hq, sqv⟩ := generic_fibre_openImmersion π W a m η e he
    let T := {s : SplitEpi m | Set.range (sectionBC s η ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ G}
    let u (s : SplitEpi m) := sectionBC s η ≫ v
    have : IsPreimmersion η := IsPreimmersion.of_isLocalization (nonZeroDivisors A)
    have vp : v ≫ p = pullback.snd m η := by
      apply (cancel_mono η).mp
      exact sqv.w.symm.trans pullback.condition
    have hadm : Admissible p (q ⁻¹' D) (u '' T) := by
      constructor
      · rintro _ ⟨s, _, rfl⟩
        change (sectionBC s η ≫ v) ≫ p = 𝟙 _
        rw [Category.assoc, vp]
        exact pullback.lift_snd ..
      · right
        refine ⟨A, ‹_›, ‹_›, ‹_›, ‹_›, M, m, ‹_›, ‹_›, _, pullback.fst _ _, v, sqv, ?_, ?_⟩
        · intro z
          change (v ≫ q) z ∉ D
          rw [hq]
          exact (pullback.fst (W.ι ≫ π) a (e.hom z)).property
        · rintro _ ⟨s, _, rfl⟩
          exact ⟨s.section_, sectionBC s η, s.id, pullback.lift_fst .., rfl⟩
    have hfin : (u '' T).Finite := fin _ hadm (by
      rintro _ ⟨s, hs, rfl⟩
      change Set.range ((sectionBC s η ≫ v) ≫ q) ⊆ G
      rw [Category.assoc, hq]
      exact hs)
    exact hfin.of_finite_image (sectionBC_comp_injective m v).injOn

end AbcDConjecture.Vojta.Geometry.Lang
