/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.NoetherianInduction
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Iso
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.NoetherianSpace
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Equiv
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Topology.Continuous
import Mathlib.Topology.Maps.Basic

/-!
# Noetherian descent for the open height bound
-/

public section

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

variable {X Y V : Scheme.{0}}

private theorem closed_lift {S : Scheme.{0}} [AlgebraicGeometry.IsReduced S]
    (i : Y ⟶ X) [IsClosedImmersion i] (x : S ⟶ X) (hx : Set.range x ⊆ Set.range i) :
    ∃ p : S ⟶ Y, p ≫ i = x := by
  have hbot : i.ker.comap x = ⊥ := by
    apply Scheme.IdealSheafData.support_eq_top_iff.mp
    rw [Scheme.IdealSheafData.support_comap]
    apply top_unique
    intro s _
    exact i.range_subset_ker_support (hx ⟨s, rfl⟩)
  have hker : i.ker ≤ x.ker := calc
    i.ker ≤ (⊥ : S.IdealSheafData).map x :=
      Scheme.IdealSheafData.le_map_iff_comap_le.mpr hbot.le
    _ = x.ker := Scheme.IdealSheafData.map_bot x
  exact ⟨IsClosedImmersion.lift i x hker, IsClosedImmersion.lift_fac i x hker⟩

private theorem isIso_residueFieldMap_of_surjectiveOnStalks (g : Y ⟶ X)
    [SurjectiveOnStalks g] (y : Y) : IsIso (g.residueFieldMap y) := by
  have hsurj : Function.Surjective (g.residueFieldMap y).hom := by
    intro a
    obtain ⟨b, rfl⟩ := Y.residue_surjective y a
    obtain ⟨c, rfl⟩ := g.stalkMap_surjective y b
    refine ⟨X.residue (g y) c, ?_⟩
    exact congrArg (fun φ ↦ φ c) (Scheme.residue_residueFieldMap g y)
  let e := RingEquiv.ofBijective (g.residueFieldMap y).hom ⟨RingHom.injective _, hsurj⟩
  exact e.toCommRingCatIso.isIso_hom

/-- Off a proper closed subset of `Y`, a monic field-valued point of `X` supported on `Y`
lifts to a monic point of `V` outside `Z` over the same field. The induced map on the
residue fields of the supports is an isomorphism. -/
theorem lifts (i : Y ⟶ X) [IsClosedImmersion i] {f : V ⟶ Y} (hf : Birat f)
    {Z : Set V} (hz : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ T : Set Y, IsClosed T ∧ T ≠ Set.univ ∧ ∀ y ∉ T,
      ∀ {F : Type} [Field F] (x : Spec (.of F) ⟶ X) [Mono x],
        x (IsLocalRing.closedPoint F) = i y →
          ∃ v : Spec (.of F) ⟶ V, v ≫ f ≫ i = x ∧ v (IsLocalRing.closedPoint F) ∉ Z ∧
            Mono v ∧ IsIso ((f ≫ i).residueFieldMap (v (IsLocalRing.closedPoint F))) := by
  obtain ⟨U, j, _, _, _, _⟩ := hf
  have ho : IsOpen (j ⁻¹' Zᶜ) := hz.isOpen_compl.preimage j.continuous
  refine ⟨((j ≫ f) '' (j ⁻¹' Zᶜ))ᶜ, ((j ≫ f).isOpenEmbedding.isOpenMap _ ho).isClosed_compl,
    ?_, ?_⟩
  · rw [← Set.nonempty_compl, compl_compl]
    obtain ⟨u, hu⟩ := j.denseRange.exists_mem_open hz.isOpen_compl (Set.nonempty_compl.mpr hn)
    exact ⟨_, ⟨u, hu, rfl⟩⟩
  intro y hy F _ x _ hx
  obtain ⟨u, hu, rfl⟩ := Set.notMem_compl_iff.mp hy
  obtain ⟨p, hp⟩ := closed_lift i x (by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w (IsLocalRing.closedPoint F), hx]
    exact ⟨_, rfl⟩)
  have hpc : p (IsLocalRing.closedPoint F) = (j ≫ f) u := by
    apply i.isClosedEmbedding.injective
    exact (congrArg (fun g : Spec (.of F) ⟶ X ↦ g (IsLocalRing.closedPoint F)) hp).trans hx
  have hpr : Set.range p ⊆ Set.range (j ≫ f) := by
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w (IsLocalRing.closedPoint F), hpc]
    exact ⟨u, rfl⟩
  let q := IsOpenImmersion.lift (j ≫ f) p hpr
  have hq : q ≫ j ≫ f = p := IsOpenImmersion.lift_fac _ _ _
  have he : (q ≫ j) ≫ f ≫ i = x := by
    simpa only [Category.assoc] using (congrArg (· ≫ i) hq).trans hp
  have hqu : q (IsLocalRing.closedPoint F) = u := by
    apply (j ≫ f).isOpenEmbedding.injective
    exact (congrArg (fun g : Spec (.of F) ⟶ Y ↦ g (IsLocalRing.closedPoint F)) hq).trans hpc
  refine ⟨q ≫ j, he, ?_, ?_, ?_⟩
  · change j (q (IsLocalRing.closedPoint F)) ∉ Z
    rw [hqu]
    exact hu
  · have : Mono ((q ≫ j) ≫ f ≫ i) := he.symm ▸ ‹Mono x›
    exact mono_of_mono (q ≫ j) (f ≫ i)
  · change IsIso ((f ≫ i).residueFieldMap (j (q (IsLocalRing.closedPoint F))))
    rw [hqu]
    have hres := isIso_residueFieldMap_of_surjectiveOnStalks ((j ≫ f) ≫ i) u
    rw [Category.assoc, Scheme.residueFieldMap_comp] at hres
    exact (isIso_comp_right_iff _ (j.residueFieldMap u)).mp hres

/-- Postcompose a field-valued point with a morphism to the ambient scheme. -/
noncomputable def pushforwardPt {K F : Type} [Field K] [Field F] [Algebra K F]
    {π : X ⟶ Spec (.of K)} (g : V ⟶ X) (v : Pt (g ≫ π) F) : Pt π F :=
  ⟨v.val ≫ g, (Category.assoc _ _ _).trans v.property⟩

private theorem normalizedLogDiscriminant_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ normalizedLogDiscriminant F := by
  rw [normalizedLogDiscriminant, NumberField.rootDiscr_def]
  apply Real.log_nonneg
  apply Real.one_le_rpow
  · exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)

private theorem count_nonneg {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] {π : X ⟶ Spec (.of K)} (M : CountingModel π) (D : Set X) (x : Pt π F) :
    0 ≤ count M D x := by
  classical
  unfold count
  refine div_nonneg (finsum_nonneg fun w ↦ ?_) (Nat.cast_nonneg _)
  split_ifs
  · apply Real.log_nonneg
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  · exact le_rfl

/-- A bound on a nonempty open of a birational model for each nontrivial integral closed
subscheme meeting the geometric open gives a uniform bound on the whole geometric open. -/
theorem globalize_bound [NoetherianSpace X]
    {K : Type} [Field K] [NumberField K] {π : X ⟶ Spec (.of K)}
    {D : Set X} {M : CountingModel π} {hH : X → ℝ} {c : ℝ} {r : ℕ}
    (hd : ∀ {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y]
      (i : Y ⟶ X) [IsClosedImmersion i], i ⁻¹' exceptionalLocus π D ≠ Set.univ →
      ∃ (V : Scheme.{0}) (f : V ⟶ Y), Birat f ∧
        ∃ Z : Set V, IsClosed Z ∧ Z ≠ Set.univ ∧
          ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
            (v : Pt ((f ≫ i) ≫ π) F) [Mono v.val],
            v.val (IsLocalRing.closedPoint F) ∉ Z → Module.finrank K F ≤ r →
              c * hH ((f ≫ i) (v.val (IsLocalRing.closedPoint F))) ≤
                normalizedLogDiscriminant F + count M D (pushforwardPt (f ≫ i) v) + C) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] (x : Pt π F) [Mono x.val],
      x.val (IsLocalRing.closedPoint F) ∉ exceptionalLocus π D → Module.finrank K F ≤ r →
        c * hH (x.val (IsLocalRing.closedPoint F)) ≤
          normalizedLogDiscriminant F + count M D x + C := by
  let P (s : X) (C : ℝ) : Prop :=
    ∀ {F : Type} [Field F] [NumberField F] [Algebra K F] (x : Pt π F) [Mono x.val],
      x.val (IsLocalRing.closedPoint F) = s → Module.finrank K F ≤ r →
        c * hH s ≤ normalizedLogDiscriminant F + count M D x + C
  have hmono (s : X) : Monotone (P s) := by
    intro a b hab ha F _ _ _ x _ hx hF
    exact (ha x hx hF).trans (add_le_add_right hab _)
  have hstep {Y : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i]
      (hi : i ⁻¹' exceptionalLocus π D ≠ Set.univ) :
      ∃ T : Set Y, IsClosed T ∧ T ≠ Set.univ ∧ ∃ C : ℝ, ∀ y ∉ T, P (i y) C := by
    cases subsingleton_or_nontrivial Y with
    | inl hY =>
      obtain ⟨y, _⟩ := Set.nonempty_compl.mpr hi
      refine ⟨∅, isClosed_empty, Set.empty_ne_univ, c * hH (i y), ?_⟩
      intro y' _ F _ _ _ x _ _ _
      rw [Subsingleton.elim y' y]
      exact le_add_of_nonneg_left
        (add_nonneg (normalizedLogDiscriminant_nonneg F) (count_nonneg M D x))
    | inr hY =>
      obtain ⟨V, f, hf, Z, hz, hn, C, hC⟩ := hd i hi
      obtain ⟨T, hT, hne, L⟩ := lifts i hf hz hn
      refine ⟨T, hT, hne, C, ?_⟩
      intro y hy F _ _ _ x _ hx hF
      obtain ⟨v, hvx, hvZ, hvmono, _⟩ := L y hy x.val hx
      have hbase : v ≫ (f ≫ i) ≫ π = Spec.algebraMap K F := by
        rw [← Category.assoc, hvx, x.property]
      let w : Pt ((f ≫ i) ≫ π) F := ⟨v, hbase⟩
      have : Mono w.val := hvmono
      have hw : pushforwardPt (f ≫ i) w = x := Subtype.ext hvx
      have hs : (f ≫ i) (w.val (IsLocalRing.closedPoint F)) = i y :=
        (congrArg (fun g : Spec (.of F) ⟶ X ↦ g (IsLocalRing.closedPoint F)) hvx).trans hx
      simpa only [hw, hs] using hC w hvZ hF
  obtain ⟨E, _, hE, C, hC⟩ := globalize (exceptionalLocus π D) P hmono hstep
  refine ⟨C, ?_⟩
  intro F _ _ _ x _ hx hF
  exact hC _ (fun h ↦ hx (hE h)) x rfl hF

end AbcDConjecture.Vojta.Geometry.OpenHeight
