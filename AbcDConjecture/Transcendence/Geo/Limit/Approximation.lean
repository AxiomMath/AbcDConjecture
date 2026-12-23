/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Limit.BasicFacts
public import AbcDConjecture.Transcendence.Geo.Limit.Defs
public import AbcDConjecture.Transcendence.Geo.Limit.Local
public import AbcDConjecture.Transcendence.Geo.Limit.OpenPair
public import AbcDConjecture.Transcendence.Geo.Limit.Tower
public import AbcDConjecture.Transcendence.Geo.Scheme.FP
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.QuasiSeparated
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.Order.Filter.Basic
import Mathlib.RingTheory.FinitePresentation

/-! # Descent of finitely presented schemes by binary gluing

If `X = Y ∪ Z` and `X`, `Y`, and `Z` are finitely presented over the limit base, descent of the
two open subschemes to finite stages implies descent of `X` by gluing along a model of their
intersection.

This yields descent of every fp scheme, by induction on the size
of an affine cover.
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits _root_.AlgebraicGeometry
open AbcDConjecture AbcDConjecture.AlgebraicGeometry

namespace AbcDConjecture.Transcendence.Spread

universe u

variable {U X Y Z W : Scheme.{u}}

namespace OpenPair

variable {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)

include h in
/-- Finite presentation of the two open pieces implies finite presentation of their union. -/
lemma isFP [CompactSpace W] [QuasiSeparatedSpace W] [CompactSpace U]
    (f : Z ⟶ W) (hj : IsFP (j ≫ f)) (hk : IsFP (k ≫ f)) : IsFP f := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace (j ≫ f)).mp inferInstance
  have : CompactSpace Y := (quasiCompact_iff_compactSpace (k ≫ f)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (j ≫ f)
  have := quasiSeparatedSpace_of_quasiSeparated (k ≫ f)
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  let : IsZariskiLocalAtSource (@LocallyOfFinitePresentation.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  have : LocallyOfFinitePresentation f :=
    IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) h.cover
      (Bool.rec hj.toLocallyOfFinitePresentation hk.toLocallyOfFinitePresentation)
  exact .mk

end OpenPair

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {S : Tower I} [S.Good]

omit [Stages I] [S.Good] in
lemma DescendsWith.comp_cartesian {T : Tower I} {f : X ⟶ T.obj ⊤} (hf : T.DescendsWith ⊤ f)
    {g : ∀ i, T.obj i ⟶ S.obj i} (hg : T.Cartesian S g) (hl : ∀ i, IsFP (g i)) :
    S.DescendsWith ⊤ (f ≫ g ⊤) :=
  hf.mono fun _ ⟨_, _, _, _, sq, _⟩ => ⟨_, _, _, inferInstance, sq.paste_vert (hg le_top), trivial⟩

lemma DescendsWith.precomp_open {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f)
    (a : X ⟶ Y) [IsOpenImmersion a] [CompactSpace X] :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := exists_stage_of_eventually hf.family
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr
    (((descendsWith_open a).weaken (fun _ _ _ => trivial)).comp_cartesian hg hl)

lemma descendsWith_glue [CompactSpace U]
    {a : U ⟶ X} {b : U ⟶ Y} {j : X ⟶ Z} {k : Y ⟶ Z} (h : OpenPair a b j k)
    {f : Z ⟶ S.obj ⊤} (hj : S.DescendsWith ⊤ (j ≫ f)) (hk : S.DescendsWith ⊤ (k ≫ f)) :
    S.DescendsWith ⊤ f := by
  -- Descend U to get a cartesian family over a tail.
  have := h.open_a
  obtain ⟨i, hi, hi'⟩ := exists_stage_of_eventually (hj.precomp_open a).family
  obtain ⟨T, g, hg, hl, -, rfl, e₀⟩ := hi' hi
  have ea : a ≫ j ≫ f = g ⊤ := (eq_of_heq e₀).symm
  have eb : b ≫ k ≫ f = g ⊤ := (h.sq.w_assoc f).symm.trans ea
  have := hg.good hl
  apply (DescendsWith.iff_after hi).mpr
  unfold DescendsWith
  -- Spread the two factorizations separately.
  filter_upwards [hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hj) (Q := @IsOpenImmersion) h.open_a ea,
    hg.spread_factorization (fun _ => inferInstance)
      ((DescendsWith.iff_after hi).mp hk) (Q := @IsOpenImmersion) h.flip.open_a eb]
  rintro m ⟨_, f₁, a₁, x, e₁, hf₁, -, _, sq₁, sqa⟩ ⟨_, f₂, b₁, y, e₂, hf₂, -, _, sq₂, sqb⟩
  -- Glue at stage m by open pushout.
  have pair := OpenPair.of_pushout a₁ b₁
  obtain ⟨f₀, rfl, rfl⟩ := pair.pushout.exists_desc f₁ f₂ (e₁.trans e₂.symm)
  obtain ⟨_, sq, -⟩ := pair.cartesian_glue h sq₁ sq₂ sqa sqb.w
  exact ⟨_, _, _, pair.isFP _ hf₁ hf₂, sq, trivial⟩

omit [S.Good] in
lemma DescendsWith.isFP {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : IsFP f := by
  obtain ⟨_, _, _, _, sq, _⟩ := top_of_eventually hf
  exact MorphismProperty.of_isPullback (P := @IsFP) sq inferInstance

lemma DescendsWith.compactSpace {P : MorphismProperty Scheme.{u}} {f : X ⟶ S.obj ⊤}
    (hf : S.DescendsWith P f) : CompactSpace X := by
  have := hf.isFP
  exact QuasiCompact.compactSpace_of_compactSpace f

lemma descendsWith_sup [QuasiSeparatedSpace X] (f : X ⟶ S.obj ⊤)
    (V W : X.Opens) (hv : S.DescendsWith ⊤ (V.ι ≫ f)) (hw : S.DescendsWith ⊤ (W.ι ≫ f)) :
    S.DescendsWith ⊤ ((V ⊔ W).ι ≫ f) := by
  have e : V ≤ V ⊔ W := le_sup_left
  have e' : W ≤ V ⊔ W := le_sup_right
  let j := X.homOfLE e
  let k := X.homOfLE e'
  have pair : OpenPair (pullback.fst j k) (pullback.snd j k) (X.homOfLE e) (X.homOfLE e') := by
    refine ⟨.of_hasPullback _ _, inferInstance, inferInstance, ?_⟩
    intro z
    change z ∈ (X.homOfLE e).opensRange ∨ z ∈ (X.homOfLE e').opensRange
    rw [Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE]
    exact z.2
  have := hv.compactSpace
  have := hw.compactSpace
  have := quasiSeparatedSpace_of_quasiSeparated (V ⊔ W).ι
  have := QuasiCompact.compactSpace_of_compactSpace
    (pullback.fst (X.homOfLE e) (X.homOfLE e'))
  exact descendsWith_glue pair
    (by rw [Scheme.homOfLE_ι_assoc]; exact hv)
    (by rw [Scheme.homOfLE_ι_assoc]; exact hw)

/-- Local criterion using the preimages of affine opens under a map. -/
lemma descendsWith_of_affineCover [QuasiSeparatedSpace X] [CompactSpace W]
    (f : X ⟶ S.obj ⊤) (g : X ⟶ W)
    (h : ∀ V : W.Opens, IsAffineOpen V → S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f)) :
    S.DescendsWith ⊤ f := by
  have claim (V : W.Opens) (hc : IsCompact (V : Set W)) :
      S.DescendsWith ⊤ ((g ⁻¹ᵁ V).ι ≫ f) := by
    refine compact_open_induction_on V hc (h _ (isAffineOpen_bot _)) ?_
    intro U _ A hu
    rw [Scheme.Hom.preimage_sup]
    exact descendsWith_sup _ _ _ hu (h A A.2)
  have ht := claim ⊤ isCompact_univ
  rw [Scheme.Hom.preimage_top] at ht
  -- transfer along iso
  let i := X.topIso.hom
  have := ht.compactSpace
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (inv i)
  exact (IsIso.inv_hom_id_assoc i f) ▸ ht.precomp_open (inv i)

lemma descendsWith_affine_target [IsAffine (S.obj ⊤)]
    (f : X ⟶ S.obj ⊤) [IsFP f] : S.DescendsWith ⊤ f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f (𝟙 X)
  intro V hv
  have : IsAffine V := hv
  exact fixedModel_descendsWith (fixedModel_top_affine (V.ι ≫ f))

lemma descendsWith_factor [IsAffine Y] (a : X ⟶ Y) [IsFP a]
    {f : Y ⟶ S.obj ⊤} (hf : S.DescendsWith ⊤ f) :
    S.DescendsWith ⊤ (a ≫ f) := by
  obtain ⟨i, hi, hi'⟩ := exists_stage_of_eventually hf.family
  obtain ⟨T, g, hg, hl, -, rfl, e⟩ := hi' hi
  cases e
  have := hg.good hl
  exact (DescendsWith.iff_after hi).mpr ((descendsWith_affine_target a).comp_cartesian hg hl)

/-- Any finitely presented morphism up top descends. -/
lemma descendsWith_fp (f : X ⟶ S.obj ⊤) [IsFP f] :
    S.DescendsWith ⊤ f := by
  have := quasiSeparatedSpace_of_quasiSeparated f
  apply descendsWith_of_affineCover f f
  intro V hv
  have : IsAffine V := hv
  have : IsFP (f ∣_ V) := IsZariskiLocalAtTarget.restrict (P := @IsFP) inferInstance _
  rw [← morphismRestrict_ι f V]
  exact descendsWith_factor _ ((descendsWith_open _).weaken (fun _ _ _ => trivial))

end Tower

theorem Approximation.assemblyStep : Approximation.{u} where
  descends := by
    intro _ _ _ _ _ _ _ f _
    exact (Tower.descendsWith_fp f).mono fun _ ⟨_, _, _, h, sq, _⟩ => ⟨_, _, _, h, sq⟩

@[instance] theorem BasicFacts.assemblyStep : BasicFacts.{u} :=
  @Tower.basicFacts_of_approximation Approximation.assemblyStep

end AbcDConjecture.Transcendence.Spread
