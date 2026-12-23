/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.DenseOpen.Positivity
public import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.LogGeneralType
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Sober
import AbcDConjecture.Transcendence.Geo.Point.Section
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Vojta.Geometry.Birational.BigPullback
import AbcDConjecture.Vojta.Geometry.Birational.Existence
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.Birational.Resolution
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionTransport
import AbcDConjecture.Vojta.Geometry.Exceptional.ResolutionIndependence
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.NoetherianInduction
import AbcDConjecture.Vojta.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Topology.Inseparable

/-!
# A uniform slope on the whole geometric open

A dense-open bound for smooth pairs gives a dense-open bound on each log-general-type
subvariety by resolution. Noetherian induction makes the exponent uniform; conversely, any
such bound forces each bad subvariety into the excluded closed set.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap comp_lineMap)
open AbcDConjecture.Transcendence.LineBundle (IsAmple)

namespace AbcDConjecture.Vojta.Geometry.Exceptional

attribute [local instance low] IsProjective.isProper

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- The bound with exponent `n` for all tests whose generic point maps to `x`. -/
@[expose] def Bound (π : X ⟶ Sp k) (D : Set X) (H : Line X) (x : X) (n : ℕ) : Prop :=
  ∀ {Y : Scheme} (f : Y ⟶ X) [IsProjective (f ≫ π)] [IsIntegral Y] [Nontrivial Y],
    SNC (f ≫ π) (f ⁻¹' D) → Big (lineMap f H) → f (genericPoint Y) = x →
      QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / lineMap f H)

variable {π : X ⟶ Sp k} {D : Set X} {H : Line X}

lemma Bound.mono {x : X} {n m : ℕ} (h : Bound π D H x n) (hn : 0 < n) (hle : n ≤ m) :
    Bound π D H x m := by
  intro Y f _ _ _ hs hb he
  have h' := h f hs hb he
  have hk := h'.mul hb.qEff
  rw [div_mul_cancel] at hk
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, mul_div_right_comm]
  exact h'.mul ((hk.of_pow hn).pow _)

lemma Bound.of_closed (i : Y ⟶ X) [IsClosedImmersion i] {y : Y} {n : ℕ}
    (h : Bound (i ≫ π) (i ⁻¹' D) (lineMap i H) y n) :
    Bound π D H (i y) n := by
  intro Z f hp _ _ hs hb he
  obtain ⟨g, rfl⟩ :=
    AbcDConjecture.AlgebraicGeometry.IsClosedImmersion.exists_lift_of_reduced f i (by
      rintro _ ⟨z, rfl⟩
      exact ((genericPoint_specializes z).map f.continuous).mem_closed
        i.isClosedEmbedding.isClosed_range ⟨y, he.symm⟩)
  rw [Category.assoc] at hp hs ⊢
  rw [comp_lineMap] at hb ⊢
  exact h g hs hb (i.isClosedEmbedding.injective he)

lemma logGeneral_of_subsingleton [CharZero k] [IsProper π] [IsIntegral X] [Subsingleton X]
    (hD : IsClosed D) (hD' : D ≠ Set.univ) : LogGeneral π D := by
  obtain ⟨V, f, hf⟩ := exists_resolves π hD hD'
  have := hf.integral
  have := hf.projective
  have : IsProper f := IsProper.of_comp f π
  have : IsIso f := isIso_of_range_subset_isoLocus .of_id_fst (by
    intro x _
    exact (Subsingleton.elim (genericPoint X) x) ▸ hf.birat.genericPoint_mem_isoLocus)
  have : Subsingleton V := f.isOpenEmbedding.injective.subsingleton
  exact ⟨V, f, hf, big_of_subsingleton _⟩

lemma subset_badUnion [CharZero k] [IsProper π]
    (hD : IsClosed D) [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hn : ¬ LogGeneral (i ≫ π) (i ⁻¹' D)) : Set.range i ⊆ badUnion π D := by
  by_cases hd : i ⁻¹' D = Set.univ
  · rintro _ ⟨y, rfl⟩
    exact .inl (show y ∈ i ⁻¹' D by rw [hd]; trivial)
  have : Nontrivial Y := by
    by_contra! h
    exact hn (logGeneral_of_subsingleton (hD.preimage i.continuous) hd)
  exact fun x hx ↦ .inr ⟨Y, inferInstance, this, i, inferInstance, hd, hn, hx⟩

variable [CharZero k] [IsProper π]

lemma badUnion_subset_of_bound (hD : IsClosed D)
    (hH : H.IsAmple) {E : Set X} (hE : IsClosed E)
    {n : ℕ} (hn : 0 < n) (b : ∀ x, x ∉ E → Bound π D H x n) :
    badUnion π D ⊆ D ∪ E := by
  rintro x (hx | ⟨Y, _, _, i, _, hd, hl, y, rfl⟩)
  · exact .inl hx
  right
  by_contra he
  obtain ⟨V, a, ha⟩ := exists_resolves (i ≫ π) (hD.preimage i.continuous) hd
  apply hl
  refine ⟨_, _, ha, ?_⟩
  have := ha.integral
  have := ha.projective
  have : IsProper a := IsProper.of_comp a (i ≫ π)
  have := ha.birat.surjective
  have := a.surjective.nontrivial
  have := isNoetherian_of_finiteType (i ≫ π)
  have := isNoetherian_of_finiteType a
  have hb : Big (lineMap (a ≫ i) H) := by
    rw [comp_lineMap]
    exact (hH.pull_affine i).big.pull_birat ha.birat
  have : IsProjective ((a ≫ i) ≫ π) := (Category.assoc a i π).symm ▸ ha.projective
  rw [← Category.assoc]
  apply (big_iff_exists_qEff_div hb).mpr
  refine ⟨n, hn, b _ ?_ (a ≫ i) (by rw [Category.assoc]; exact ha.snc) hb rfl⟩
  obtain ⟨v, rfl⟩ := a.surjective y
  exact fun h ↦ he (((genericPoint_specializes v).map (a ≫ i).continuous).mem_closed hE h)

omit [IsProper π] [CharZero k] in
lemma denseOpen (canon : CanonicalSpec) (lcd : DenseOpen.DenseOpenStatement k)
    [CharZero k] [IsSeparated π] (hl : LogGeneral π D) (H : Line X) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ ∃ n : ℕ, 0 < n ∧ ∀ x ∈ U, Bound π D H x n := by
  obtain ⟨V, a, ha, hk⟩ := hl
  have := ha.integral
  have := ha.projective
  have := ha.proper
  obtain ⟨W, ho, hne, n, hn, good⟩ := lcd _ _ ha.snc hk (lineMap a H)
  obtain ⟨U, hd, hiso, hU⟩ := ha.birat.exists_dense_open_preimage_subset
    (U := ⟨W, ho⟩) (ho.dense hne)
  refine ⟨U, hd, n, hn, ?_⟩
  rintro x hx Y f hp _ _ hs hb rfl
  obtain ⟨Z, b, g, hr, e⟩ := exists_resolves_lift a f (f ≫ π) hs.isClosed
    (Set.nonempty_compl.mp hs.dense_compl.nonempty) ⟨_, hiso hx⟩
  have := hr.integral
  have := hr.proper
  have := hr.birat.surjective
  have := b.surjective.nontrivial
  have := isNoetherian_of_finiteType (f ≫ π)
  have := hs.smooth
  have ep : g ≫ a ≫ π = b ≫ f ≫ π := by rw [← Category.assoc, e, Category.assoc]
  have el : lineMap g (lineMap a H) = lineMap b (lineMap f H) := by
    simpa only [comp_lineMap, MonoidHom.comp_apply] using congrArg (fun i ↦ lineMap i H) e
  have ed : g ⁻¹' (a ⁻¹' D) = b ⁻¹' (f ⁻¹' D) := by
    change (g ≫ a) ⁻¹' D = (b ≫ f) ⁻¹' D
    rw [e]
  have : IsProjective (g ≫ a ≫ π) := ep.symm ▸ hr.projective
  apply (canon.qEff_resolves_iff hs.nc hr n (lineMap f H)).mp
  rw [← ep, ← el, ← ed]
  apply good g
  · rw [ep, ed]
    exact hr.snc
  · rw [el]
    exact hb.pull_birat hr.birat
  · obtain ⟨z, hz⟩ := b.surjective (genericPoint Y)
    refine ⟨z, hU (x := g z) ?_⟩
    change (g ≫ a) z ∈ U
    rwa [e, Scheme.Hom.comp_apply, hz]

variable (canon : CanonicalSpec) (lcd : DenseOpen.DenseOpenStatement k)
include canon lcd

lemma maximal (hD : IsClosed D) (hH : H.IsAmple) :
    IsClosed (badUnion π D) ∧
    ∃ n : ℕ, 0 < n ∧ ∀ x, x ∉ badUnion π D → Bound π D H x n := by
  have := isNoetherian_of_finiteType π
  obtain ⟨E, he, hle, n, b⟩ := globalize (badUnion π D)
    (fun x m ↦ Bound π D H x (m + 1))
    (fun _ _ _ hm b ↦ b.mono (Nat.succ_pos _) (Nat.succ_le_succ hm))
    (by
      intro Y _ i _ hn
      have hl : LogGeneral (i ≫ π) (i ⁻¹' D) := by
        by_contra h
        exact hn (Set.preimage_eq_univ_iff.mpr (subset_badUnion hD i h))
      obtain ⟨U, hd, _ | n, hn', hU⟩ := denseOpen canon lcd hl (lineMap i H)
      · simp at hn'
      refine ⟨_, U.isOpen.isClosed_compl, ?_, n,
        fun y hy ↦ Bound.of_closed i (hU y (not_not.mp hy))⟩
      exact Set.nonempty_compl.mp (by rw [compl_compl]; exact hd.nonempty))
  have eq : badUnion π D = D ∪ E :=
    (badUnion_subset_of_bound hD hH he (Nat.succ_pos _) b).antisymm
      (Set.union_subset Set.subset_union_left hle)
  exact ⟨eq.symm ▸ hD.union he, n + 1, Nat.succ_pos _, fun x h ↦ b x (fun hx ↦ h (hle hx))⟩

omit [IsProper π] in
lemma badUnion_closed [IsProjective π] (hD : IsClosed D) : IsClosed (badUnion π D) :=
  have ⟨_, hH⟩ := IsProjective.exists_isAmple π
  (maximal canon lcd hD hH).1

omit [IsProper π] in
lemma badUnion_ne_univ [IsProjective π] (hD : IsClosed D) (hD' : D ≠ Set.univ)
    (hl : LogGeneral π D) : badUnion π D ≠ Set.univ := by
  obtain ⟨H, hH⟩ := IsProjective.exists_isAmple π
  obtain ⟨U, hd, n, hn, b⟩ := denseOpen canon lcd hl H
  obtain ⟨x, hxD, hx⟩ := hd.inter_open_nonempty _ hD.isOpen_compl (Set.nonempty_compl.mpr hD')
  intro h
  rcases badUnion_subset_of_bound hD hH U.isOpen.isClosed_compl hn
    (fun x hx ↦ b x (not_not.mp hx)) (h.symm ▸ Set.mem_univ x) with hx' | hx'
  · exact hxD hx'
  · exact hx' hx

end AbcDConjecture.Vojta.Geometry.Exceptional
