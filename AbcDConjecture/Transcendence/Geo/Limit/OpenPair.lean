/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.QuasiSeparated
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Binary open covers of schemes

Two open immersions covering a scheme exhibit the scheme as the pushout along their intersection.
Compactness and quasi-separatedness can be tested on the cover, and cartesian squares glue along
it.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace AbcDConjecture.Transcendence.Spread

universe u

variable {U X Y Z W : Scheme.{u}}

/-- `Z` is covered by two opens with intersection `U`. -/
structure OpenPair (a : U ⟶ X) (b : U ⟶ Y) (j : X ⟶ Z) (k : Y ⟶ Z) : Prop where
  /-- The intersection is the pullback of the two inclusions. -/
  sq : IsPullback a b j k
  /-- The first inclusion into the union is an open immersion. -/
  left : IsOpenImmersion j
  /-- The second inclusion into the union is an open immersion. -/
  right : IsOpenImmersion k
  /-- Every point of the union is in one of the two opens. -/
  covers (z : Z) : z ∈ Set.range j ∨ z ∈ Set.range k

namespace OpenPair

variable {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)

include h

/-- Swap the two opens of a binary cover. -/
lemma flip : OpenPair b a k j :=
  ⟨h.sq.flip, h.right, h.left, fun z => (h.covers z).symm⟩

/-- The intersection embeds as an open in the first member of the cover. -/
lemma open_a : IsOpenImmersion a :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.sq.flip h.right

/-- The open cover indexed by `Bool`, with the first open at `false`. -/
@[implicit_reducible] def cover : Z.OpenCover where
  I₀ := Bool
  X := Bool.rec X Y
  f := Bool.rec j k
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => (h.covers z).elim (fun hz => ⟨false, hz⟩) (fun hz => ⟨true, hz⟩), ?_⟩
    exact Bool.rec h.left h.right

private lemma compatible {f : X ⟶ W} {g : Y ⟶ W} (e : a ≫ f = b ≫ g) :
    pullback.fst j k ≫ f = pullback.snd j k ≫ g := by
  obtain ⟨m, hm, hm'⟩ := h.sq.exists_lift _ _ (pullback.condition (f := j) (g := k))
  rw [← hm, ← hm', Category.assoc, Category.assoc, e]

/-- The union is the pushout along the intersection. -/
lemma pushout : IsPushout a b j k := by
  refine .mk' h.sq.w (fun _ _ _ e e' => h.cover.hom_ext _ _ (Bool.rec e e')) ?_
  intro T f g e
  let u : ∀ i, h.cover.X i ⟶ T := Bool.rec f g
  have hu (i i') : pullback.fst (h.cover.f i) (h.cover.f i') ≫ u i =
      pullback.snd _ _ ≫ u i' := by
    cases i <;> cases i'
    · exact congrArg (· ≫ f) (fst_eq_snd_of_mono_eq (h.cover.f false))
    · exact h.compatible e
    · exact h.flip.compatible e.symm
    · exact congrArg (· ≫ g) (fst_eq_snd_of_mono_eq (h.cover.f true))
  exact ⟨_, h.cover.ι_glueMorphisms u hu false, h.cover.ι_glueMorphisms u hu true⟩

/-- The first inclusion is quasi-compact if the inclusion of the overlap into the second
open is quasi-compact. -/
lemma qc_left [QuasiCompact b] : QuasiCompact j := by
  have := h.left
  have : IsZariskiLocalAtTarget (@QuasiCompact.{u}) :=
    @HasAffineProperty.instIsZariskiLocalAtTarget _ _
      instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat
  apply IsZariskiLocalAtTarget.of_openCover (P := @QuasiCompact) h.cover
  intro i
  cases i
  · change QuasiCompact (pullback.snd j j)
    infer_instance
  · change QuasiCompact (pullback.snd j k)
    rw [← h.sq.isoPullback_inv_snd]
    infer_instance

/-- A set is compact if both its preimages along the inclusions are compact. -/
lemma isCompact {s : Set Z} (hj : IsCompact (j ⁻¹' s)) (hk : IsCompact (k ⁻¹' s)) :
    IsCompact s := by
  have hu : Set.range j ∪ Set.range k = Set.univ := Set.eq_univ_of_forall h.covers
  have hv := (hj.image j.continuous).union (hk.image k.continuous)
  rwa [Set.image_preimage_eq_inter_range, Set.image_preimage_eq_inter_range,
    ← Set.inter_union_distrib_left, hu, Set.inter_univ] at hv

/-- The union of two quasi-compact opens is quasi-compact. -/
lemma compactSpace [CompactSpace X] [CompactSpace Y] : CompactSpace Z :=
  ⟨h.isCompact isCompact_univ isCompact_univ⟩

/-- Quasi-separatedness of the pieces and quasi-compactness of the overlap inclusions imply
quasi-separatedness of the union. -/
lemma quasiSeparatedSpace [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y]
    [QuasiCompact a] [QuasiCompact b] : QuasiSeparatedSpace Z := by
  have := h.qc_left
  have := h.flip.qc_left
  refine ⟨fun A B ha hca hb hcb => ?_⟩
  have H {T : Scheme.{u}} [QuasiSeparatedSpace T] (f : T ⟶ Z) [QuasiCompact f] :
      IsCompact (f ⁻¹' (A ∩ B)) :=
    (QuasiCompact.isCompact_preimage _ ha hca).inter_of_isOpen
      (QuasiCompact.isCompact_preimage _ hb hcb)
      (ha.preimage f.continuous) (hb.preimage f.continuous)
  exact h.isCompact (H j) (H k)

variable {U' X' Y' Z' W' : Scheme.{u}}
  {a' : U' ⟶ X'} {b' : U' ⟶ Y'} {j' : X' ⟶ Z'} {k' : Y' ⟶ Z'}
  {u : U' ⟶ U} {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {s : W' ⟶ W}

/-- Pulling back the two opens and their intersection gives a binary open cover. -/
lemma pull (hj : IsPullback x j' j z) (hk : IsPullback y k' k z)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y)
    (e : a' ≫ j' = b' ≫ k') :
    OpenPair a' b' j' k' where
  sq := by
    refine (IsPullback.of_right ?_ e.symm hk).flip
    rw [← hb, ← hj.w]
    exact ha.paste_horiz h.sq.flip
  left := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hj h.left
  right := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hk h.right
  covers t := by
    have e₁ := Scheme.image_preimage_eq_of_isPullback hj Set.univ
    have e₂ := Scheme.image_preimage_eq_of_isPullback hk Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e₁ e₂
    rw [e₁, e₂]
    exact h.covers _

/-- Compatible cartesian squares on a binary open cover glue to a cartesian square. -/
lemma cartesian_glue (h' : OpenPair a' b' j' k') {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (hj : IsPullback x (j' ≫ f') (j ≫ f) s)
    (hk : IsPullback y (k' ≫ f') (k ≫ f) s)
    (ha : IsPullback u a' a x) (hb : u ≫ b = b' ≫ y) :
    ∃ z, IsPullback z f' f s ∧ j' ≫ z = x ≫ j ∧ k' ≫ z = y ≫ k := by
  have sq := IsPullback.of_hasPullback f s
  obtain ⟨ι, ιl, ιr⟩ := sq.exists_lift (x ≫ j) _ ((Category.assoc ..).trans hj.w)
  obtain ⟨κ, κl, κr⟩ := sq.exists_lift (y ≫ k) _ ((Category.assoc ..).trans hk.w)
  have pair : OpenPair a' b' ι κ := by
    refine h.pull (.of_bot ?_ ιl.symm sq) (.of_bot ?_ κl.symm sq) ha hb ?_
    · rw [ιr]
      exact hj
    · rw [κr]
      exact hk
    · apply sq.hom_ext
      · rw [Category.assoc, ιl, Category.assoc, κl,
          ← Category.assoc, ← ha.w, Category.assoc, h.sq.w, ← Category.assoc, hb, Category.assoc]
      · rw [Category.assoc, ιr, Category.assoc, κr, h'.sq.w_assoc]
  let i := IsPushout.isoIsPushout _ _ h'.pushout pair.pushout
  have ej : j' ≫ i.hom = ι := IsPushout.inl_isoIsPushout_hom ..
  have ek : k' ≫ i.hom = κ := IsPushout.inr_isoIsPushout_hom ..
  have hi : IsPullback i.hom f' (pullback.snd f s) (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id]
      apply h'.pushout.hom_ext
      · rw [← Category.assoc, ej, ιr]
      · rw [← Category.assoc, ek, κr]⟩
  have hc := hi.paste_horiz sq
  rw [Category.id_comp] at hc
  exact ⟨_, hc, by rw [← Category.assoc, ej, ιl], by rw [← Category.assoc, ek, κl]⟩

omit h in
/-- The pushout of two open immersions is covered by the two glued schemes. -/
lemma of_pushout (a : U ⟶ X) (b : U ⟶ Y) [IsOpenImmersion a] [IsOpenImmersion b] :
    OpenPair a b (pushout.inl a b) (pushout.inr a b) := by
  have : IsOpenImmersion (pushout.inl a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.left))
  have : IsOpenImmersion (pushout.inr a b) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span a b) WalkingSpan.right))
  refine ⟨IsOpenImmersion.isPullback _ _ _ _ pushout.condition.symm ?_,
    inferInstance, inferInstance, ?_⟩
  · ext y
    change pushout.inr a b y ∈ Set.range (pushout.inl a b) ↔ y ∈ Set.range b
    constructor
    · rintro ⟨x, e⟩
      obtain ⟨k, f, g, t, -, ht⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span a b) (i := .left) (j := .right)).mp e
      cases g
      · cases f
      · exact ⟨t, ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨a t, by rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply]⟩
  · intro z
    obtain ⟨i, t, e⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span a b) z
    rcases i with (_ | (_ | _))
    · rw [← colimit.w _ WalkingSpan.Hom.fst, Scheme.Hom.comp_apply] at e
      exact Or.inl ⟨_, e⟩
    · exact Or.inl ⟨_, e⟩
    · exact Or.inr ⟨_, e⟩

end OpenPair

end AbcDConjecture.Transcendence.Spread
