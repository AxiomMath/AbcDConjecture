/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Module.RingHom
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.ToNat
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens

/-! # Transport of log general type across a ground-field isomorphism -/

public section

namespace AbcDConjecture.Vojta

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private theorem kaehler_comp_iso {X S T : Scheme.{0}} (π : X ⟶ S) (s : S ⟶ T) [IsIso s]
    (M : X.Modules) (h : IsKaehlerDifferentialSheaf π M) :
    IsKaehlerDifferentialSheaf (π ≫ s) M := by
  -- Every open of S and every section on it can be reached from T along the isomorphism.
  have hopens (U : S.Opens) : ∃ V : T.Opens, (TopologicalSpace.Opens.map s.base).obj V = U := by
    refine ⟨s.homeomorph.opensCongr U, ?_⟩
    ext x
    change s.homeomorph.symm (s.homeomorph x) ∈ U ↔ x ∈ U
    rw [Homeomorph.symm_apply_apply]
  obtain ⟨d, hd⟩ := h
  let d' : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map (π ≫ s).base)
      M.val (π ≫ s).c :=
    { d := d.d
      d_mul := d.d_mul
      d_map := d.d_map
      d_app := fun {U} a ↦
        d.d_app (X := Opposite.op ((TopologicalSpace.Opens.map s.base).obj U.unop)) (s.app _ a) }
  refine ⟨d', fun N ↦ ⟨?_, ?_⟩⟩
  · intro f g heq
    apply (hd N).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    have hdEq := congrArg PresheafOfModulesOfCommRing.Derivation.d heq
    exact hdEq
  · intro b
    let b' : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map π.base)
        N.val π.c :=
      { d := b.d
        d_mul := b.d_mul
        d_map := b.d_map
        d_app := by
          intro U a
          obtain ⟨V, hV⟩ := hopens U.unop
          have hU : U = Opposite.op ((TopologicalSpace.Opens.map s.base).obj V) := by
            rw [hV]
          subst U
          obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (s.app V)).2 a
          exact b.d_app (X := Opposite.op V) a }
    obtain ⟨f, hf⟩ := (hd N).2 b'
    refine ⟨f, PresheafOfModulesOfCommRing.Derivation.ext ?_⟩
    have hdEq := congrArg PresheafOfModulesOfCommRing.Derivation.d hf
    exact hdEq

private theorem canonical_comp_iso_iff {K L : Type} [Field K] [Field L]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ Spec (.of L)) [IsIso s]
    (M : X.Modules) : Canonical (π ≫ s) M ↔ Canonical π M := by
  have forward {K' L' : Type} [Field K'] [Field L']
      (p : X ⟶ Spec (.of K')) (t : Spec (.of K') ⟶ Spec (.of L')) [IsIso t]
      (h : Canonical p M) : Canonical (p ≫ t) M := by
    obtain ⟨hM, n, N, hd, hn, he⟩ := h
    exact ⟨hM, n, N, kaehler_comp_iso p t N hd, hn, he⟩
  exact ⟨fun h ↦ by simpa [Category.assoc] using forward (π ≫ s) (inv s) h, forward π s⟩

private theorem dimensionOfSections_spec_iso {K L : Type} [Field K] [Field L]
    {X : Scheme.{0}} (π : X ⟶ Spec (.of K)) (e : L ≃+* K) (M : X.Modules) :
    dimensionOfSections (π ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) M =
      dimensionOfSections π M := by
  let f := CommRingCat.ofHom e.toRingHom
  have hmap : (Scheme.ΓSpecIso (.of L)).inv ≫ (π ≫ Spec.map f).appTop =
      f ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  let : Module L Γ(M, ⊤) := Module.compHom Γ(M, ⊤)
    ((Scheme.ΓSpecIso (.of L)).inv ≫ (π ≫ Spec.map f).appTop).hom
  let : Module K Γ(M, ⊤) := Module.compHom Γ(M, ⊤)
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop).hom
  change Module.finrank L Γ(M, ⊤) = Module.finrank K Γ(M, ⊤)
  apply congrArg Cardinal.toNat
  apply rank_eq_of_equiv_equiv e (AddEquiv.refl _) e.bijective
  intro r m
  change (((Scheme.ΓSpecIso (.of L)).inv ≫ (π ≫ Spec.map f).appTop) r) • m =
    (((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop) (e r)) • m
  rw [hmap]
  rfl

/-- Changing to an isomorphic ground field preserves log general type. -/
theorem generalType_spec_iso {K L : Type} [Field K] [Field L] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of K)) (e : L ≃+* K) (D : Set X) (h : GeneralType π D) :
    GeneralType (π ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) D := by
  let s := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := by
    change IsIso e.toCommRingCatIso.hom
    infer_instance
  have : IsIso s := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  obtain ⟨V, f, ⟨hV, hsm, hpr, hbir, hnc⟩, hbig⟩ := h
  have hpr' : Projective ((f ≫ π) ≫ s) := by
    obtain ⟨ι, hι, g, hg⟩ := hpr
    refine ⟨ι, hι, g, ?_⟩
    rw [← Category.comp_id g, ← prod.lift_map]
    infer_instance
  have hlog : logK (π ≫ s) D f = logK π D f := by
    unfold logK logCanonicalBundle
    rw [← Category.assoc]
    congr 1
    funext B
    apply propext
    unfold IsLogCanonicalBundle
    simp only [canonical_comp_iso_iff]
  refine ⟨V, f, ⟨hV, ?_, ?_, hbir, hnc⟩, ?_⟩
  · rw [← Category.assoc]; infer_instance
  · rw [← Category.assoc]; exact hpr'
  · rw [hlog, ← Category.assoc]
    rcases hbig with ⟨d, hd, C, hC⟩
    exact ⟨d, hd, C, by simpa only [dimensionOfSections_spec_iso] using hC⟩

end AbcDConjecture.Vojta
