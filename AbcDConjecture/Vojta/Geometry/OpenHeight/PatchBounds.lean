/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Geometry.OpenHeight.NoetherianDescent
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Geometry.Birational.BigPullback
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Irreducible

/-! # From rational effectivity to the open height bound

On each tested resolution the slope margin gives a positive coefficient for the error term of the
truncated inequality. A lower Weil-height bound and uniform counting comparison yield a truncated
bound on the open patches for Noetherian descent.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt unitOpen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (comp_lineMap lineMap)

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

/-- Rational effectivity compares two Weil heights off the zero locus of the section. -/
private lemma lower_of_qeff (π : X ⟶ Spec (.of K)) [IsProper π]
    {L A : Line X} {hL hA : X → ℝ} (h₁ : IsWeil L hL) (h₂ : IsWeil A hA)
    {a b : ℕ} (hb : 0 < b) (hq : QEff (L ^ b / A ^ a)) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : pt X F), x.support ∉ Z →
        (a : ℝ) / b * hA x.support + C ≤ hL x.support := by
  obtain ⟨n, hn, s, hs, y, hy⟩ := hq
  obtain ⟨C, hC⟩ := (((h₁.pow b).div (h₂.pow a)).pow n).lower centerSpec π hs
  refine ⟨(unitOpen X s : Set X)ᶜ, (unitOpen X s).isOpen.isClosed_compl, ?_,
    C / ((n : ℝ) * b), ?_⟩
  · rw [← Set.nonempty_compl, compl_compl]
    exact ⟨y, hs.mem_unitOpen.mpr hy⟩
  intro F _ _ x hx
  have hlo := hC x (hs.mem_unitOpen.mp (Set.notMem_compl_iff.mp hx))
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    (a : ℝ) / b * hA x.support + C / ((n : ℝ) * b) =
        ((n : ℝ) * (a * hA x.support) + C) / ((n : ℝ) * b) := by
      field_simp
    _ ≤ hL x.support := by
      apply (div_le_iff₀ (mul_pos hn' hb')).mpr
      linarith only [hlo]

/-- A rational margin above `c` which is effective on a resolution of each tested subvariety
suffices to globalize the truncated bound. The remaining arithmetic inputs are a framed log
canonical Weil height and a counting model whose truncated count is at most the original count
plus a constant, uniformly over the field of values off the inverse boundary. -/
public theorem openHeightBound_of_truncatedBound (T : ClosedPointTruncatedBound)
    (π : X ⟶ Spec (.of K)) (hp : Projective π) {D : Set X} (hD : IsClosed D)
    {A : Line X} (hamp : A.IsAmple) {hH : X → ℝ} (hHweil : IsWeil A hH)
    (M : CountingModel π) {r : ℕ} (hr : 1 ≤ r) {c : ℝ} {a b : ℕ}
    (hb : 0 < b) (hca : c < (a : ℝ) / b)
    (hresolve : ∀ {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y]
      (i : Y ⟶ X) [IsClosedImmersion i], i ⁻¹' exceptionalLocus π D ≠ Set.univ →
      ∃ (V : Scheme.{0}) (f : V ⟶ Y), Resolution (i ≫ π) (i ⁻¹' D) f ∧
        QEff (logCanonical ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D) ^ b / lineMap (f ≫ i) A ^ a))
    (hheight : ∀ {Y V : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (f : V ⟶ Y),
      Resolution (i ≫ π) (i ⁻¹' D) f →
      ∃ hL : V → ℝ, IsWeil (logCanonical ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D)) hL)
    (hcount : ∀ {Y V : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] (f : V ⟶ Y),
      Resolution (i ≫ π) (i ⁻¹' D) f →
      ∃ (N : CountingModel ((f ≫ i) ≫ π)) (C : ℝ),
        ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
          (v : Pt ((f ≫ i) ≫ π) F), v.val (IsLocalRing.closedPoint F) ∉ (f ≫ i) ⁻¹' D →
          count N ((f ≫ i) ⁻¹' D) v ≤ count M D (pushforwardPt (f ≫ i) v) + C) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
      (x : Pt π F) [Mono x.val], x.val (IsLocalRing.closedPoint F) ∉ exceptionalLocus π D →
      Module.finrank K F ≤ r → c * hH (x.val (IsLocalRing.closedPoint F)) ≤
        normalizedLogDiscriminant F + count M D x + C := by
  have := (Comparison.projective_iff π).mp hp
  have : IsProper π := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper π
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian X := ⟨⟩
  apply globalize_bound
  intro Y _ _ i _ hi
  obtain ⟨V, f, hf, hq⟩ := hresolve i hi
  let g := f ≫ i
  let E := g ⁻¹' D
  have := hf.1
  have hbir := hf.2.2.2.1
  have : Smooth (g ≫ π) := by simpa only [g, Category.assoc] using hf.2.1
  have := (Comparison.projective_iff (g ≫ π)).mp (by
    simpa only [g, Category.assoc] using hf.2.2.1)
  have hproper : IsProper (g ≫ π) := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper _
  have hnc : NC (g ≫ π) E := by
    have e : E = f ⁻¹' (i ⁻¹' D) := Set.ext fun _ => Iff.rfl
    rw [e, show g ≫ π = f ≫ i ≫ π from Category.assoc ..]
    exact ((Comparison.resolution_iff (hD.preimage i.continuous)).mp hf).snc.nc
  have hbig : Big (lineMap g A) := by
    have : IsProper (f ≫ i ≫ π) := by simpa only [g, Category.assoc] using hproper
    have : IsProper f := IsProper.of_comp f (i ≫ π)
    have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (i ≫ π)
    have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (i ≫ π)
    change Big (lineMap (f ≫ i) A)
    rw [comp_lineMap]
    exact (hamp.pull_affine i).big.pull_birat hbir
  obtain ⟨hL, hLweil⟩ := hheight i f hf
  obtain ⟨Z, hZ, hZne, C₁, hlow⟩ := lower_of_qeff (g ≫ π) hLweil (hHweil.pull g) hb hq
  obtain ⟨N, C₃, hcompare⟩ := hcount i f hf
  obtain ⟨S, hS, hSne, hES, C₂, htrunc⟩ :=
    T (g ≫ π) E hnc N (lineMap g A) hbig hL _ hLweil (hHweil.pull g) r hr _ (sub_pos.mpr hca)
  refine ⟨V, f, hbir, Z ∪ S, hZ.union hS, ?_, C₂ + C₃ - C₁, ?_⟩
  · intro he
    have hu := isPreirreducible_iff_isClosed_union_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ V).2 Z S hZ hS he.symm.subset
    rw [Set.univ_subset_iff, Set.univ_subset_iff] at hu
    exact hu.elim hZne hSne
  intro F _ _ _ v _ hv hdeg
  let x : pt V F := ⟨v.val⟩
  have : Mono x.hom := ‹Mono v.val›
  have habs : Module.finrank ℚ F ≤ r * Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K F, mul_comm r]
    exact Nat.mul_le_mul_left _ hdeg
  have h₁ := hlow x (fun h => hv (Or.inl h))
  have h₂ := htrunc x (fun h => hv (Or.inr h)) habs
  rw [show countingValue N E x = count N E v from countingValue_eq N E v] at h₂
  have h₃ := hcompare v (fun h => hv (Or.inr (hES h)))
  change (a : ℝ) / b * hH (g x.support) + C₁ ≤ hL x.support at h₁
  change hL x.support ≤ normalizedLogDiscriminant F + count N E v +
    ((a : ℝ) / b - c) * hH (g x.support) + C₂ at h₂
  change c * hH (g x.support) ≤ normalizedLogDiscriminant F +
    count M D (pushforwardPt g v) + (C₂ + C₃ - C₁)
  linarith only [h₁, h₂, h₃]

end AbcDConjecture.Vojta.Geometry.OpenHeight
