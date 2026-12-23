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
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Defs.Basic

/-!
# Transferring integral sections to points of the generic fibre

Separatedness makes this transfer injective. The identified generic fibre of the model
embeds in the ambient base change as an open subscheme.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace AbcDConjecture.Vojta.Geometry.Lang

/-- Sections of a separated model are determined by their generic values, even after composing
with a monomorphism from the generic fibre. -/
public lemma sectionBC_comp_injective {A F : Type} [CommRing A] [Field F] [Algebra A F]
    [IsFractionRing A F] {M X : Scheme.{0}} (m : M ⟶ Spec (.of A)) [IsSeparated m]
    (v : pullback m (Spec.algebraMap A F) ⟶ X) [Mono v] :
    Function.Injective (fun s : SplitEpi m => sectionBC s (Spec.algebraMap A F) ≫ v) := by
  have hinj := IsFractionRing.injective A F
  have : _root_.IsReduced A := isReduced_of_injective (algebraMap A F) hinj
  have : IsDominant (Spec.algebraMap A F) := by
    constructor
    change DenseRange (PrimeSpectrum.comap (algebraMap A F))
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  intro s t h
  apply SplitEpi.ext
  apply ext_of_isDominant_of_isSeparated m (s.id.trans t.id.symm) (Spec.algebraMap A F)
  simpa only [sectionBC, pullback.lift_fst] using
    congrArg (· ≫ pullback.fst m (Spec.algebraMap A F)) ((cancel_mono v).mp h)

/-- A generic fibre identified with the base change of an open subscheme embeds as an open
subscheme of the base change of the ambient scheme. Its projection to the generic base still
exhibits it as the generic fibre of the model. -/
public lemma generic_fibre_openImmersion {S T X A M : Scheme.{0}} (π : X ⟶ S) (W : X.Opens)
    (i : T ⟶ S) (m : M ⟶ A) (generic : T ⟶ A)
    (e : pullback m generic ≅ pullback (W.ι ≫ π) i)
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) :
    ∃ v : pullback m generic ⟶ pullback π i, IsOpenImmersion v ∧
      v ≫ pullback.fst π i = e.hom ≫ pullback.fst (W.ι ≫ π) i ≫ W.ι ∧
      IsPullback (pullback.fst m generic) (v ≫ pullback.snd π i) m generic := by
  let j := pullback.map (W.ι ≫ π) i π i W.ι (𝟙 T) (𝟙 S) (Category.comp_id _) (by simp)
  have : IsOpenImmersion j := Scheme.pullback_map_isOpenImmersion ..
  refine ⟨e.hom ≫ j, inferInstance, ?_, ?_⟩
  · simp [j]
  · rw [Category.assoc, show j ≫ pullback.snd π i = pullback.snd (W.ι ≫ π) i by simp [j], he]
    exact IsPullback.of_hasPullback m generic

end AbcDConjecture.Vojta.Geometry.Lang
