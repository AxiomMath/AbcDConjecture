/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Topology.KrullDimension
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Order

/-! # Degree, bigness and slopes on integral curves -/

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped NNReal AbcDConjecture.Vojta.Comparison

namespace AbcDConjecture.Threshold

/-- A closed integral curve in an irreducible one-dimensional scheme fills the ambient space. -/
public theorem curve_range_eq_univ {X : Scheme.{0}} [IrreducibleSpace X]
    (hd : topologicalKrullDim X = 1) (c : Vojta.Curve X) : Set.range c.i = Set.univ := by
  let : IsIntegral c.C := c.integral
  let : IsClosedImmersion c.i := c.closed
  let e := IsClosedImmersion.isClosedEmbedding c.i
  let F : IrreducibleCloseds X := ⟨Set.range c.i,
    Set.image_univ ▸ (IrreducibleSpace.isIrreducible_univ c.C).image c.i
      c.i.continuous.continuousOn,
    e.isClosed_range⟩
  let : OrderTop (IrreducibleCloseds X) :=
    { top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
      le_top := fun _ => Set.subset_univ _ }
  suffices F = ⊤ from congrArg (fun T : IrreducibleCloseds X => (T : Set X)) this
  by_contra hF
  have hm : IsMin F := Order.krullDim_le_one_iff_forall_isMin.mp hd.le F hF
  have hfull (Z : IrreducibleCloseds c.C) : (Z : Set c.C) = Set.univ := by
    let W : IrreducibleCloseds X := ⟨c.i '' (Z : Set c.C),
      Z.isIrreducible.image c.i c.i.continuous.continuousOn, e.isClosedMap _ Z.isClosed⟩
    have hw : W ≤ F := Set.image_subset_range _ _
    have heq : W = F := le_antisymm hw (hm hw)
    exact Set.image_injective.mpr e.injective ((congrArg (fun T : IrreducibleCloseds X =>
      (T : Set X)) heq).trans Set.image_univ.symm)
  have : Subsingleton (IrreducibleCloseds c.C) :=
    ⟨fun Z W => SetLike.coe_injective ((hfull Z).trans (hfull W).symm)⟩
  have h0 : topologicalKrullDim c.C ≤ 0 := Order.krullDim_nonpos_of_subsingleton
  rw [c.dim] at h0
  exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 1 by decide)) h0

private theorem mult_eq_length_of_span {X : Scheme.{0}} {L : X.Modules}
    (s : Γ(L, ⊤)) (x : X)
    (e : (L.presheaf.stalk x : Type) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    {J : Ideal (X.presheaf.stalk x)} (hJ : Ideal.span {e (L.presheaf.germ ⊤ x trivial s)} = J) :
    Vojta.mult L s x = Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ J) := by
  apply (Submodule.Quotient.equiv _ J e ?_).length_eq
  rw [Submodule.map_span, Set.image_singleton]
  exact hJ

/-- In any stalk frame, a section whose coordinate generates the `a`-th power of the
maximal ideal of a DVR has vanishing multiplicity `a`. -/
public theorem mult_eq_of_span_maximalIdeal_pow {X : Scheme.{0}} {L : X.Modules}
    (s : Γ(L, ⊤)) (x : X) [IsDomain (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (e : (L.presheaf.stalk x : Type) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x) (a : ℕ)
    (he : Ideal.span {e (L.presheaf.germ ⊤ x trivial s)} =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ a) : Vojta.mult L s x = a := by
  rw [mult_eq_length_of_span s x e he]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal _ a

private theorem lineOf_degree_eq_zeros {X : Scheme.{0}} [Nonempty X] (hf : Vojta.CurveFacts X)
    {I : X.IdealSheafData} {L : X.Modules} (h : Vojta.LineOf I L) :
    ∃ s : Γ(L, ⊤), s ≠ 0 ∧ Vojta.degree L = Vojta.zeros L s ∧
      ∀ x, Vojta.mult L s x = Module.length (X.presheaf.stalk x)
        (X.presheaf.stalk x ⧸ Vojta.idealAt I x) := by
  obtain ⟨hL, s, hs⟩ := h
  have hn : s ≠ 0 := by
    rintro rfl
    obtain ⟨e, _, he⟩ := hs (Classical.ofNonempty : X)
    exact (nonZeroDivisors.ne_zero he) (by rw [map_zero, map_zero])
  refine ⟨s, hn, hf.section_deg L hL s hn, fun x => ?_⟩
  obtain ⟨e, he, _⟩ := hs x
  exact mult_eq_length_of_span s x e he.symm

private def selfCurve (X : Scheme.{0}) [IsIntegral X] (hd : topologicalKrullDim X = 1) :
    Vojta.Curve X := ⟨X, inferInstance, hd, 𝟙 X, inferInstance⟩

private theorem numClass_apply_eq_degree {X : Scheme.{0}} [IsIntegral X]
    (hd : topologicalKrullDim X = 1) (hf : Vojta.NumericalFacts X) (hl : Vojta.LineFacts X)
    {L : X.Modules} (hL : Vojta.IsLine L) (c : Vojta.Curve X) :
    Vojta.numClass L c = (Vojta.degree L : ℝ) := by
  have hr : Set.range (selfCurve X hd).i = Set.univ := Set.range_id
  rw [hf.curves L hL c (selfCurve X hd) ((curve_range_eq_univ hd c).trans hr.symm)]
  let e := (Scheme.Modules.pullbackId X).app L
  exact congrArg (fun d : ℤ => (d : ℝ))
    ((hf.curve hd).iso _ _ (hl.pull (𝟙 X) L hL) e)

/-- Once one effective divisor has positive degree, the pseudoeffective cone on an integral
curve is exactly the nonnegative constant functions on the curve tests. -/
public theorem pseudoeff_eq_nonneg_constant {X : Scheme.{0}} [IsIntegral X]
    (hd : topologicalKrullDim X = 1) (hf : Vojta.NumericalFacts X) (hl : Vojta.LineFacts X)
    {I : X.IdealSheafData} {P : X.Modules} (hI : Vojta.IsEffectiveCartier I)
    (hP : Vojta.LineOf I P) (hp : 0 < Vojta.degree P) :
    Vojta.pseudoeff X = {f | ∃ a : ℝ, 0 ≤ a ∧ ∀ c : Vojta.Curve X, f c = a} := by
  let c₀ := selfCurve X hd
  let S : Set (Vojta.Curve X → ℝ) := {f | ∀ c, f c = f c₀ ∧ 0 ≤ f c}
  have hS : IsClosed S := by
    have hclosed (c : Vojta.Curve X) : IsClosed
        {f : Vojta.Curve X → ℝ | f c = f c₀ ∧ 0 ≤ f c} :=
      (isClosed_eq (continuous_apply c) (continuous_apply c₀)).inter
        (isClosed_le continuous_const (continuous_apply c))
    have hS : S = ⋂ c, {f : Vojta.Curve X → ℝ | f c = f c₀ ∧ 0 ≤ f c} := by
      ext f
      change (∀ c, f c = f c₀ ∧ 0 ≤ f c) ↔
        f ∈ ⋂ c, {f : Vojta.Curve X → ℝ | f c = f c₀ ∧ 0 ≤ f c}
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hS]
    exact isClosed_iInter hclosed
  suffices h : Vojta.pseudoeff X = S by
    rw [h]
    ext f
    exact ⟨fun hf' => ⟨f c₀, (hf' c₀).2, fun c => (hf' c).1⟩,
      fun ⟨a, ha, hf'⟩ c => ⟨(hf' c).trans (hf' c₀).symm, (hf' c).symm ▸ ha⟩⟩
  change closure _ = S
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hS
    intro f hf'
    induction hf' using Submodule.span_induction with
    | mem f hf' =>
      obtain ⟨L, ⟨I, _, hL⟩, rfl⟩ := hf'
      obtain ⟨s, _, hs, _⟩ := lineOf_degree_eq_zeros (hf.curve hd) hL
      intro c
      rw [numClass_apply_eq_degree hd hf hl hL.1 c, numClass_apply_eq_degree hd hf hl hL.1 c₀, hs]
      exact ⟨rfl, by positivity⟩
    | zero => exact fun _ => ⟨rfl, le_rfl⟩
    | add f g _ _ h₁ h₂ =>
      exact fun c => ⟨congrArg₂ (· + ·) (h₁ c).1 (h₂ c).1, add_nonneg (h₁ c).2 (h₂ c).2⟩
    | smul a f _ h =>
      exact fun c => ⟨congrArg ((a : ℝ) * ·) (h c).1, mul_nonneg a.coe_nonneg (h c).2⟩
  · intro f hf'
    have hp' : 0 < (Vojta.degree P : ℝ) := by exact_mod_cast hp
    let a : ℝ≥0 := ⟨f c₀ / Vojta.degree P, div_nonneg (hf' c₀).2 hp'.le⟩
    have eq : f = a • Vojta.numClass P := by
      funext c
      change f c = (f c₀ / Vojta.degree P) * Vojta.numClass P c
      rw [numClass_apply_eq_degree hd hf hl hP.1 c, div_mul_cancel₀ _ hp'.ne']
      exact (hf' c).1
    apply subset_closure
    rw [eq]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨P, ⟨I, hI, hP⟩, rfl⟩)

/-- On an integral curve, slopes are tested by the single inequality on degrees. -/
public theorem slopes_eq_of_curve {X : Scheme.{0}} [IsIntegral X]
    (hd : topologicalKrullDim X = 1) (hf : Vojta.NumericalFacts X) (hl : Vojta.LineFacts X)
    {I : X.IdealSheafData} {P L H : X.Modules} (hI : Vojta.IsEffectiveCartier I)
    (hP : Vojta.LineOf I P) (hp : 0 < Vojta.degree P)
    (hL : Vojta.IsLine L) (hH : Vojta.IsLine H) :
    Vojta.slopes L H = {t : ℝ | 0 ≤ t ∧ t * Vojta.degree H ≤ Vojta.degree L} := by
  rw [Vojta.slopes, pseudoeff_eq_nonneg_constant hd hf hl hI hP hp]
  ext t
  have heq (c : Vojta.Curve X) : (Vojta.numClass L - t • Vojta.numClass H) c =
      (Vojta.degree L : ℝ) - t * Vojta.degree H := by
    rw [Pi.sub_apply, Pi.smul_apply, numClass_apply_eq_degree hd hf hl hL c,
      numClass_apply_eq_degree hd hf hl hH c, smul_eq_mul]
  change (0 ≤ t ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ c : Vojta.Curve X, _ = a) ↔ _
  refine and_congr_right fun _ => ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ?_⟩
  · have h₀ := h (selfCurve X hd)
    rw [heq] at h₀
    exact sub_nonneg.mp (h₀.symm ▸ ha)
  · exact ⟨_, sub_nonneg.mpr h, heq⟩

end AbcDConjecture.Threshold
