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
public import AbcDConjecture.Vojta.Geometry.Lang.FinitenessCriterion
public import AbcDConjecture.Vojta.Geometry.Marking.GenericInclusions
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
import AbcDConjecture.Transcendence.Geo.Proj.BaseChange
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Lang.IntegralLifts
import AbcDConjecture.Vojta.Geometry.Lang.Subvarieties
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Specializing an admissible family

Sections arising from an admissible generic family avoid the marked boundary on a common
open neighbourhood of the generic point. Over that open their specializations still form
admissible families. In the integral case this uses a model spread over the base open,
retaining the sections of the original arithmetic model.
-/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace AbcDConjecture.Vojta.Geometry.Lang

/-- A field essentially of finite type over `A` is the fraction field of a finite-type
`A`-subalgebra. -/
public lemma finite_subalg (A K : Type) [CommRing A] [Field K] [Algebra A K]
    [Algebra.EssFiniteType A K] :
    ∃ R : Subalgebra A K, Algebra.FiniteType A R ∧ IsFractionRing R K := by
  let R := Algebra.EssFiniteType.subalgebra A K
  have eq : Algebra.EssFiniteType.submonoid A K = nonZeroDivisors R := by
    ext x
    rw [mem_nonZeroDivisors_iff_ne_zero]
    change IsUnit (x : K) ↔ x ≠ 0
    rw [isUnit_iff_ne_zero]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  refine ⟨R, inferInstance, ?_⟩
  change IsLocalization (nonZeroDivisors R) K
  rw [← eq]
  infer_instance

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra.FiniteType ℤ A]

private lemma ring_factor [Algebra.EssFiniteType ℤ K] (a : Spec (.of K) ⟶ Spec (.of A)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra.FiniteType ℤ R)
      (_ : Algebra R K) (_ : IsFractionRing R K) (b : Spec (.of R) ⟶ Spec (.of A)),
      Spec.algebraMap R K ≫ b = a := by
  let : Algebra A K := (Spec.preimage a).hom.toAlgebra
  have := Algebra.EssFiniteType.of_comp ℤ A K
  obtain ⟨R, ft, frac⟩ := finite_subalg A K
  refine ⟨R, inferInstance, Algebra.FiniteType.trans ‹_› ft, inferInstance,
    frac, Spec.algebraMap A R, ?_⟩
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((algebraMap R K).comp (algebraMap A R))) = a
  rw [← IsScalarTower.algebraMap_eq]
  exact Spec.map_preimage a

variable {X M F : Scheme.{0}}

private lemma admissible_of_diagram [Algebra.EssFiniteType ℤ K]
    {p : X ⟶ Spec (.of K)} {D : Set X} {P : Set (Spec (.of K) ⟶ X)}
    (rat : ∀ x ∈ P, x ≫ p = 𝟙 _)
    {a : Spec (.of K) ⟶ Spec (.of A)} {m : M ⟶ Spec (.of A)}
    [LocallyOfFiniteType m] [QuasiCompact m]
    {i : F ⟶ M} {v : F ⟶ X} (sq : IsPullback i (v ≫ p) m a)
    (avoid : ∀ z, v z ∉ D)
    (lift : ∀ x ∈ P, ∃ (s : Spec (.of A) ⟶ M) (y : Spec (.of K) ⟶ F),
      s ≫ m = 𝟙 _ ∧ y ≫ i = a ≫ s ∧ y ≫ v = x) :
    Admissible p D P := by
  obtain ⟨R, _, _, _, _, b, rfl⟩ := ring_factor a
  let c := Spec.algebraMap R K
  let i' := pullback.lift i ((v ≫ p) ≫ c)
    (f := m) (g := b) (by rw [Category.assoc, sq.w])
  have i₁ : i' ≫ pullback.fst m b = i := pullback.lift_fst ..
  have i₂ : i' ≫ pullback.snd m b = (v ≫ p) ≫ c := pullback.lift_snd ..
  refine ⟨rat, .inr ⟨R, ‹_›, ‹_›, ‹_›, ‹_›, _, pullback.snd m b, inferInstance,
    inferInstance, F, i', v, .of_right (by rw [i₁]; exact sq) i₂ (.of_hasPullback ..),
    avoid, ?_⟩⟩
  intro x hx
  obtain ⟨s, y, sm, yi, yv⟩ := lift x hx
  refine ⟨pullback.lift (b ≫ s) (𝟙 _) (by rw [Category.assoc, sm,
      Category.comp_id, Category.id_comp]), y, pullback.lift_snd .., ?_, yv⟩
  apply pullback.hom_ext
  · rw [Category.assoc, i₁, Category.assoc, pullback.lift_fst, yi, Category.assoc]
  · rw [Category.assoc, i₂, ← Category.assoc, ← Category.assoc,
      yv, rat x hx, Category.id_comp, Category.assoc, pullback.lift_snd, Category.comp_id]

variable {C Z : Scheme.{0}}

/-- On the open `U` the sections in `H` avoid the boundary and yield admissible families in
all fibres over essentially finite-type fields. -/
public structure Control (π : Z ⟶ C) (B : Set Z) (H : Set (C ⟶ Z)) (U : C.Opens) : Prop where
  /-- The sections avoid `B` over `U`. -/
  avoid : ∀ f ∈ H, ∀ x ∈ U, f x ∉ B
  /-- Families of rational points given by specializing the sections are admissible. -/
  adm {L : Type} [Field L] [Algebra.EssFiniteType ℤ L] (t : Spec (.of L) ⟶ U.toScheme)
    {W : Scheme.{0}} {j : W ⟶ Z} {q : W ⟶ Spec (.of L)}
    (sq : IsPullback j q π (t ≫ U.ι)) {Q : Set (Spec (.of L) ⟶ W)}
    (rat : ∀ x ∈ Q, x ≫ q = 𝟙 _)
    (values : ∀ x ∈ Q, ∃ f ∈ H, x ≫ j = t ≫ U.ι ≫ f) :
    Admissible q (j ⁻¹' B) Q

variable {π : Z ⟶ C} {B : Set Z} {H : Set (C ⟶ Z)}

private lemma control_integral {U : C.Opens} {u : U.toScheme ⟶ Spec (.of A)}
    {m : M ⟶ Spec (.of A)} [LocallyOfFiniteType m] [QuasiCompact m]
    {R : Scheme.{0}} {l : R ⟶ M} {r : R ⟶ U.toScheme} {g : R ⟶ Z}
    (pb : IsPullback l r m u) (hg : g ≫ π = r ≫ U.ι)
    (avoid : ∀ z, g z ∉ B)
    (lift : ∀ f ∈ H, ∃ (s : Spec (.of A) ⟶ M) (h : U.toScheme ⟶ R),
      s ≫ m = 𝟙 _ ∧ h ≫ l = u ≫ s ∧ h ≫ r = 𝟙 _ ∧ h ≫ g = U.ι ≫ f) :
    Control π B H U where
  avoid f hf x hx := by
    obtain ⟨_, h, -, -, -, e⟩ := lift f hf
    change (U.ι ≫ f) ⟨x, hx⟩ ∉ B
    rw [← e]
    exact avoid (h ⟨x, hx⟩)
  adm {L} _ _ t {W} {j} {q} sq {Q} rat values := by
    let v := sq.lift (pullback.fst r t ≫ g) (pullback.snd r t) (by
      rw [Category.assoc, hg, pullback.condition_assoc])
    have vj : v ≫ j = pullback.fst r t ≫ g := sq.lift_fst ..
    have vq : v ≫ q = pullback.snd r t := sq.lift_snd ..
    have sqv : IsPullback (pullback.fst r t ≫ l) (v ≫ q) m (t ≫ u) := by
      rw [vq]
      exact (IsPullback.of_hasPullback ..).paste_horiz pb
    refine admissible_of_diagram rat sqv ?_ ?_
    · intro z
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, vj]
      exact avoid _
    intro x hx
    obtain ⟨f, hf, xj⟩ := values x hx
    obtain ⟨s, h, sm, hl, hr, he⟩ := lift f hf
    refine ⟨s, pullback.lift (t ≫ h) (𝟙 _) (by rw [Category.assoc, hr,
      Category.comp_id, Category.id_comp]), sm, ?_, ?_⟩
    · rw [pullback.lift_fst_assoc, Category.assoc, hl, Category.assoc]
    apply sq.hom_ext
    · rw [Category.assoc, vj, pullback.lift_fst_assoc, Category.assoc, he, xj]
    · rw [Category.assoc, vq, pullback.lift_snd, rat x hx]

private lemma control_empty {U : C.Opens} (sec : ∀ f ∈ H, f ≫ π = 𝟙 C)
    (avoid : ∀ z ∈ B, π z ∉ U) : Control π B H U where
  avoid f hf x hx mem := avoid _ mem (by
    rw [← Scheme.Hom.comp_apply, sec f hf]
    exact hx)
  adm {L} _ _ t {W} {j} {q} sq {Q} rat _ := by
    refine ⟨rat, .inl (Set.eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro z mem
    apply avoid (j z) mem
    rw [← Scheme.Hom.comp_apply, sq.w]
    exact (t (q z)).property

/-- A proper model of an admissible generic family admits one generic neighbourhood that
controls both boundary avoidance and admissibility of the sections after specialization. -/
public lemma control [IsIntegral C] [IsLocallyNoetherian C] [IsProper π]
    {η : Spec (.of K) ⟶ C} (hη : IsGenericInclusion η) (hB : IsClosed B)
    {p : X ⟶ Spec (.of K)} {j : X ⟶ Z} (sq : IsPullback j p π η)
    {P : Set (Spec (.of K) ⟶ X)} (hP : Admissible p (j ⁻¹' B) P)
    (sec : ∀ f ∈ H, f ≫ π = 𝟙 C)
    (gen : ∀ f ∈ H, ∃ x ∈ P, x ≫ j = η ≫ f) :
    ∃ U : C.Opens, genericPoint C ∈ U ∧ Control π B H U := by
  let o := IsLocalRing.closedPoint K
  by_cases hd : j ⁻¹' B = ∅
  · refine ⟨⟨(π '' B)ᶜ, (π.isClosedMap _ hB).isOpen_compl⟩, ?_,
      control_empty sec (fun z hz e => e ⟨z, hz, rfl⟩)⟩
    rintro ⟨z, hz, e⟩
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback sq z o
      (e.trans (hη.apply_eq _).symm)
    exact Set.eq_empty_iff_forall_notMem.mp hd y hz
  obtain ⟨U, e, rfl, A, _, _, u, M, m, _, _, R, l, r, g, pb, hg, av, lift⟩ :=
    hP.spread hd hη π j sq.w hB le_rfl
  refine ⟨U, by rw [← hη.apply_eq o]; exact (e o).property, control_integral pb hg av ?_⟩
  intro f hf
  obtain ⟨x, hx, xj⟩ := gen f hf
  obtain ⟨s, t, sm, tl, tr, eq⟩ := lift x hx
  refine ⟨s, t, sm, tl, tr, ?_⟩
  have := hη.isDominant
  have := IsDominant.of_comp_of_isOpenImmersion e U.ι
  apply ext_of_isDominant_of_isSeparated π _ e
  · rw [eq, xj, Category.assoc]
  · rw [Category.assoc, hg, ← Category.assoc, tr, Category.assoc U.ι,
      sec f hf, Category.id_comp, Category.comp_id]

/-! ### Finiteness in a specialization fibre -/

variable {k L : Type} [Field k] [Field L]

private lemma exceptional_baseChange_subset {p : Z ⟶ Spec (.of k)} (props : PairFacts p B)
    (i : Spec (.of L) ⟶ Spec (.of k)) :
    exceptionalLocus (pullback.snd p i) (pullback.fst p i ⁻¹' B) ⊆
      pullback.fst p i ⁻¹' exceptionalLocus p B := by
  let a := Spec.algebraMap L (AlgebraicClosure L)
  let s := pullback.fst (pullback.snd p i) a
  have sq := (IsPullback.of_hasPullback (pullback.snd p i) a).paste_horiz
    (IsPullback.of_hasPullback p i)
  rintro _ ⟨y, hy, rfl⟩
  change y ∈ (s ≫ pullback.fst p i) ⁻¹' exceptionalLocus p B
  rw [props.geometric sq]
  exact hy

private lemma exceptional_subvariety {p : Z ⟶ Spec (.of k)} (props : PairFacts p B)
    {W : Scheme.{0}} (j : W ⟶ Z) [IsClosedImmersion j]
    (q : W ⟶ Spec (.of L)) (i : Spec (.of L) ⟶ Spec (.of k)) (e : j ≫ p = q ≫ i) :
    exceptionalLocus q (j ⁻¹' B) ⊆ j ⁻¹' exceptionalLocus p B := by
  suffices ∃ h, h ≫ pullback.fst p i = j ∧ h ≫ pullback.snd p i = q by
    obtain ⟨h, rfl, rfl⟩ := this
    have := IsClosedImmersion.of_comp h (pullback.fst p i)
    change _ ⊆ h ⁻¹' (pullback.fst p i ⁻¹' exceptionalLocus p B)
    exact (exceptional_mono (pullback.snd p i) (pullback.fst p i ⁻¹' B) h).trans
      (Set.preimage_mono (exceptional_baseChange_subset props i))
  exact ⟨pullback.lift j q e, pullback.lift_fst .., pullback.lift_snd ..⟩

/-- If the controlled section values at a closed fibre avoid the ambient exceptional locus,
the finiteness theorem over its field of definition gives finitely many distinct values. -/
public lemma Control.finite {c : C ⟶ Spec (.of k)} {U : C.Opens} (ctrl : Control π B H U)
    (hπ : Projective π) (hB : IsClosed B) (props : PairFacts (π ≫ c) B)
    [Algebra.EssFiniteType ℤ L] (ih : Finiteness L)
    (t : Spec (.of L) ⟶ U.toScheme) [IsClosedImmersion (t ≫ U.ι)]
    (sec : ∀ f ∈ H, f ≫ π = 𝟙 C)
    (good : ∀ f ∈ H, ∀ z, ((t ≫ U.ι) ≫ f) z ∉ exceptionalLocus (π ≫ c) B) :
    (((t ≫ U.ι) ≫ ·) '' H).Finite := by
  let j := pullback.fst π (t ≫ U.ι)
  let q := pullback.snd π (t ≫ U.ι)
  have sq : IsPullback j q π (t ≫ U.ι) := .of_hasPullback ..
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.fst π (t ≫ U.ι)))
  have hq : Projective q := (Comparison.projective_iff q).mpr
    (AbcDConjecture.AlgebraicGeometry.IsProjective.of_isPullback sq
      ((Comparison.projective_iff π).mp hπ))
  let Q := {x | x ≫ q = 𝟙 _ ∧ ∃ f ∈ H, x ≫ j = t ≫ U.ι ≫ f}
  have hadm : Admissible q (j ⁻¹' B) Q :=
    ctrl.adm t sq (fun _ hx => hx.1) (fun _ hx => hx.2)
  have fin : Q.Finite := by
    refine ih q hq (hB.preimage j.continuous) hadm ?_
    rintro x ⟨-, f, hf, e⟩ z mem
    apply good f hf z
    rw [Category.assoc, ← e]
    exact exceptional_subvariety props j q ((t ≫ U.ι) ≫ c) (by
      rw [← Category.assoc, sq.w, Category.assoc]) mem
  refine (fin.image (· ≫ j)).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  change (t ≫ U.ι) ≫ f ∈ (· ≫ j) '' Q
  rw [Category.assoc]
  exact ⟨sq.lift (t ≫ U.ι ≫ f) (𝟙 _) (by
    rw [Category.assoc, Category.assoc, sec f hf, Category.id_comp,
      Category.comp_id]), ⟨sq.lift_snd .., f, hf, sq.lift_fst ..⟩, sq.lift_fst ..⟩

end AbcDConjecture.Vojta.Geometry.Lang
