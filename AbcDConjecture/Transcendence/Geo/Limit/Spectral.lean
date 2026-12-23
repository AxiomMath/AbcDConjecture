/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Limit.Base
public import AbcDConjecture.Transcendence.Geo.Spectral.Basic
public import AbcDConjecture.Transcendence.Geo.Spectral.TopTower
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.Constructible
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Topology.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Spectral.ConstructibleTopology

/-!
# Points and topology of approximation towers

A good tower is a limit of spectral spaces, hence we can test patch
emptiness on the limit. As an application we show that a jointly
surjective family of fp morphisms spreads to a jointly surjective
family at a finite stage.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter AlgebraicGeometry

namespace AbcDConjecture.Transcendence.Spread.Tower
open Spectral

universe u

variable {I : Type u} [Preorder I] [OrderTop I] (X : Tower I)

private lemma exists_residue {A B : Scheme.{u}} (f : A ⟶ B) (x : A) (y : B)
    (h : f x = y) :
    ∃ a : B.residueField y ⟶ A.residueField x,
      Spec.map a ≫ B.fromSpecResidueField y = A.fromSpecResidueField x ≫ f := by
  subst y
  exact ⟨_, f.SpecMap_residueFieldMap_fromSpecResidueField x⟩

/-- Compatible points of stages lift to the apex. -/
lemma Limiting.points [Stages I] {X : Tower I} (hX : X.Limiting)
    (x : ∀ i : Stage I, X.obj i)
    (hx : ∀ ⦃i j : Stage I⦄ (h : i.val ≤ j.val), X.map h (x j) = x i) :
    ∃ y : X.obj ⊤, ∀ i, X.map le_top y = x i := by
  choose a ha using fun i j h => exists_residue _ _ _ (@hx i j h)
  let b (i : Stage I) := (X.obj i).fromSpecResidueField (x i)
  let F : Stage I ⥤ CommRingCat.{u} := {
    obj i := (X.obj i).residueField (x i)
    map f := a _ _ (leOfHom f)
    map_id i := Spec.map_injective (by rw [← cancel_mono (b i), ha]; simp [b])
    map_comp {i j k} f g := Spec.map_injective (by
      rw [← cancel_mono (b i), ha, Spec.map_comp, Category.assoc, ha,
        ← Category.assoc, ha, Category.assoc, X.map_comp]) }
  have (i : Stage I) : Nontrivial (F.obj i) :=
    inferInstanceAs (Nontrivial ((X.obj i).residueField (x i)))
  have : Nontrivial (colimit F : CommRingCat) :=
    CommRingCat.FilteredColimits.nontrivial (colimit.isColimit F)
  let z : Spec (colimit F) := Classical.ofNonempty
  obtain ⟨f, hf⟩ := hX.exists_lift (fun i => Spec.map (colimit.ι F i) ≫ b i)
    (by
      intro i j h
      rw [← colimit.w F (homOfLE (show i ≤ j from h)), Spec.map_comp,
        Category.assoc, Category.assoc]
      exact congrArg _ (ha i j h).symm)
  refine ⟨f z, fun i => ?_⟩
  rw [← Scheme.Hom.comp_apply, hf, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply (x i) _

/-- The underlying topological tower, with the scheme at `⊤` as the cone vertex. -/
abbrev topTower : TopTower (Stage I) where
  obj i := X.obj i
  tip := X.obj ⊤
  step h := ⟨X.map h, (X.map h).continuous⟩
  proj _ := ⟨X.map le_top, (X.map le_top).continuous⟩
  step_refl _ := by ext; simp
  step_trans _ _ := by ext; simp [← Scheme.Hom.comp_apply]
  step_proj _ := by ext; simp [← Scheme.Hom.comp_apply]

variable [Stages I] [X.Good]

/-- A good scheme tower is limiting on its underlying spectral spaces. -/
lemma spectralLimit : X.topTower.IsSpectralLimit where
  obj i := show SpectralSpace (X.obj i) from .mk
  tip := show SpectralSpace (X.obj ⊤) from .mk
  step h := (X.map h).isSpectralMap
  proj _ := (X.map le_top).isSpectralMap
  points := X.limiting.points
  detect {x y} h := by
    have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
    have B := isBasis_preimage_isAffineOpen X.diagram X.cone X.isLimit
    refine (specializes_iff_subbasis B.eq_generateFrom).mpr ?_
    rintro _ ⟨_, ⟨i, V, -, rfl⟩, rfl⟩
    exact specializes_iff_forall_open.mp (h i.unop) _ V.isOpen

/-- A local-to-global principle for obtaining eventual results on all points.

`P` is a condition on points, open in patch topology and stable under
passage to a later stage. Suppose that for each limit point the condition
holds at its projection at *some* stage. Then it holds globally at all
sufficiently large stages. -/
lemma eventually_forall (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hmono : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) → P j x)
    (h : ∀ y : X.obj ⊤, ∃ i ≠ ⊤, P i (X.map le_top y)) :
    ∀ᶠ i in stages I, ∀ x, P i x := by
  let a := Classical.ofNonempty (α := Stage I)
  obtain ⟨j, -, hj⟩ := X.spectralLimit.detect_empty
    (fun i (_ : a ≤ i) => {x | ¬P i x}) (fun i _ => hopen i)
    (fun _ _ _ e x hx => mt (hmono e x) hx) (by
      intro y hy
      obtain ⟨i, hi, hiy⟩ := h y
      obtain ⟨j, ej, e⟩ := exists_ge_ge a ⟨i,hi⟩
      exact hy j ej (hmono e _ (by
        change P i (X.map e (X.map le_top y))
        rwa [← Scheme.Hom.comp_apply, map_comp]))) le_rfl
  refine (eventually_ge_stages j.property).mono fun i e x => hmono e x ?_
  exact not_not.mp (Set.eq_empty_iff_forall_notMem.mp hj _)

open Topology

/-- On a compact space, constructible sets are closed in the patch topology. -/
lemma patchClosed {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {s : Set A} (hs : IsConstructible s) : IsPatchClosed s := by
  suffices h : IsClopen[constructibleTopology A] s from h.1
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact _ ho hr => exact hr.isCompact.isClopen_constructibleTopology_of_isOpen ho
  | union _ _ _ _ ih jh => exact @IsClopen.union A (constructibleTopology A) _ _ ih jh
  | compl _ _ ih => exact @IsClopen.compl A (constructibleTopology A) _ ih

lemma eventually_forall_cart (P : ∀ i, X.obj i → Prop)
    (hopen : ∀ i, IsPatchClosed {x | ¬P i x})
    (hcart : ∀ ⦃i j⦄ (h : i ≤ j) x, P i (X.map h x) ↔ P j x)
    (h : ∀ y, P ⊤ y) : ∀ᶠ i in stages I, ∀ x, P i x := by
  obtain ⟨i, hi⟩ := exists_stage I
  exact X.eventually_forall P hopen (fun _ _ e x => (hcart e x).mp)
    (fun y => ⟨i,hi,(hcart _ _).mpr (h y)⟩)

variable {X}

lemma eventually_jointly_surjective_of_pullback {α : Sort*}
    {Y : α → I → Scheme.{u}} (f : ∀ a i, Y a i ⟶ X.obj i)
    (hcart : ∀ a ⦃i j⦄ (e : i ≤ j), ∃ u, IsPullback u (f a j) (f a i) (X.map e))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hqc : ∀ a i, QuasiCompact (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) := by
  refine X.eventually_forall_cart _ ?_ ?_ hc
  · intro i
    have e : {x | ¬ ∃ a, x ∈ Set.range (f a i)} = ⋂ a, (Set.range (f a i))ᶜ := by ext; simp
    rw [e]
    refine @isClosed_iInter _ _ (constructibleTopology (X.obj i)) _ fun a => patchClosed ?_
    rw [isConstructible_compl, ← Set.image_univ]
    exact (f a i).isConstructible_image .univ
  · intro i j h x
    refine exists_congr fun a => ?_
    obtain ⟨u, hu⟩ := hcart a h
    have e := Scheme.image_preimage_eq_of_isPullback hu Set.univ
    simp only [Set.preimage_univ, Set.image_univ] at e
    rw [e]; rfl

lemma eventually_jointly_surjective {α : Sort*}
    {Y : α → Tower I} [∀ a, (Y a).Good] (f : ∀ a i, (Y a).obj i ⟶ X.obj i)
    (hcart : ∀ a, (Y a).Cartesian X (f a))
    (hlfp : ∀ a i, LocallyOfFinitePresentation (f a i))
    (hc : ∀ x, ∃ a, x ∈ Set.range (f a ⊤)) :
    ∀ᶠ i in stages I, ∀ x, ∃ a, x ∈ Set.range (f a i) :=
  eventually_jointly_surjective_of_pullback f (fun a _ _ e => ⟨_, hcart a e⟩) hlfp
    (fun _ _ => inferInstance) hc

instance spreads_surjective : Spreads @Surjective where
  eventually := by
    intro _ _ _ _ Y X _ _ f hf hl h
    exact
      (eventually_jointly_surjective (Y := fun _ : Unit => Y)
        (fun _ => f) (fun _ => hf) (fun _ => hl)
        (fun x => ⟨(), (f ⊤).surjective x⟩)).mono fun _ h' =>
          ⟨fun x => (h' x).choose_spec⟩

/-! ## Opens -/

variable (X)

lemma eventually_isAffine (h : IsAffine (X.obj ⊤)) :
    ∀ᶠ i in stages I, IsAffine (X.obj i) := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,hi⟩ := Scheme.exists_isAffine_of_isLimit X.diagram X.cone X.isLimit
  change IsAffine (X.obj i.unop) at hi
  exact (eventually_ge_stages i.unop.property).mono fun _ e => isAffine_of_isAffineHom (X.map e)

lemma descends_open (U : (X.obj ⊤).Opens) (h : IsCompact (U : Set (X.obj ⊤))) :
    ∀ᶠ i in stages I, ∃ V : (X.obj i).Opens, IsCompact (V : Set (X.obj i)) ∧
      X.map le_top ⁻¹ᵁ V = U := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,V,hV,e⟩ := exists_preimage_eq X.diagram X.cone X.isLimit U h
  exact (eventually_ge_stages i.unop.property).mono fun _ g =>
    ⟨X.map g ⁻¹ᵁ V, QuasiCompact.isCompact_preimage (f := X.map g) _ V.isOpen hV,
      by rw [← Scheme.Hom.comp_preimage, map_comp]; exact e⟩

end AbcDConjecture.Transcendence.Spread.Tower
