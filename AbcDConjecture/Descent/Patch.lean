/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Geometry.OpenHeight.NoetherianDescent
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Point.Basic
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Vojta.Geometry.Counting.Model
import AbcDConjecture.Vojta.Geometry.Counting.Truncation
import AbcDConjecture.Vojta.Geometry.Height.HeightAndCounting
import AbcDConjecture.Vojta.Geometry.Height.Metric
import all AbcDConjecture.Vojta.Geometry.OpenHeight.NoetherianDescent
import all AbcDConjecture.Vojta.Geometry.OpenHeight.PatchBounds
import AbcDConjecture.Vojta.Geometry.TruncatedBound
import AbcDConjecture.Vojta.Statements
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Irreducible

/-! # A height bound on a single resolution patch -/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry.Descent

/-- An effective rational twist on a smooth source gives a rational height estimate on a
nonempty open, measured with the original counting model. -/
public theorem exists_height_patch {k : Type} [Field k]
    [NumberField k] {X V : Scheme.{0}} (π : X ⟶ Spec (.of k)) (g : V ⟶ X)
    [IsIntegral V] [IsProper (g ≫ π)] [Smooth (g ≫ π)] {D : Set X} (hD : IsClosed D)
    (hnc : NC (g ≫ π) (g ⁻¹' D)) (M : CountingModel π) {H : Line X} {h : X → ℝ}
    (hH : IsWeil H h) (hA : Big (lineMap g H)) {a b : ℕ} {c : ℝ}
    (hb : 0 < b) (hca : c < (a : ℝ) / b)
    (he : QEff (logCanonical (g ≫ π) (g ⁻¹' D) ^ b / lineMap g H ^ a)) :
    ∃ Z : Set V, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ, ∀ v : Pt (g ≫ π) k,
      v.val (IsLocalRing.closedPoint k) ∉ Z → c * h (g (v.val (IsLocalRing.closedPoint k))) ≤
        count M D (OpenHeight.pushforwardPt g v) + C := by
  let E := g ⁻¹' D
  obtain ⟨u, hu⟩ := exists_isWeil (g ≫ π) (logCanonical (g ≫ π) E)
  have hAg := hH.pull g
  obtain ⟨Z₁, hZ₁, hZ₁ne, C₁, hlow⟩ :=
    OpenHeight.lower_of_qeff (g ≫ π) hu hAg hb he
  obtain ⟨N, -, -, -⟩ := Model.strict_model (g ≫ π) M.S₀
  obtain ⟨C₃, hcompare⟩ := M.pull N g hD
  obtain ⟨Z₂, hZ₂, hZ₂ne, hEZ₂, C₂, htrunc⟩ :=
    closedPointTruncatedBound (g ≫ π) E hnc N (lineMap g H) hA u _ hu hAg
      1 le_rfl _ (sub_pos.mpr hca)
  refine ⟨Z₁ ∪ Z₂, hZ₁.union hZ₂, ?_, normalizedLogDiscriminant k + C₂ + C₃ - C₁, ?_⟩
  · intro heq
    have hu := isPreirreducible_iff_isClosed_union_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ V).2 Z₁ Z₂ hZ₁ hZ₂ heq.symm.subset
    rw [Set.univ_subset_iff, Set.univ_subset_iff] at hu
    exact hu.elim hZ₁ne hZ₂ne
  intro v hv
  let x : pt V k := ⟨v.val⟩
  have hsection : v.val ≫ (g ≫ π) = 𝟙 _ := by
    simpa [Spec.algebraMap] using v.property
  have : Mono x.hom := by
    have : Mono (v.val ≫ (g ≫ π)) := by rw [hsection]; infer_instance
    exact mono_of_mono v.val (g ≫ π)
  have h₁ := hlow x (fun h ↦ hv (Or.inl h))
  have h₂ := htrunc x (fun h ↦ hv (Or.inr h)) (by rw [one_mul])
  rw [show countingValue N E x = count N E v from countingValue_eq N E v] at h₂
  have h₃ := hcompare x (fun h ↦ hv (Or.inr (hEZ₂ h)))
  change |countingValue N E x - countingValue M D ⟨(OpenHeight.pushforwardPt g v).val⟩| ≤ C₃ at h₃
  rw [countingValue_eq N E v, countingValue_eq M D (OpenHeight.pushforwardPt g v)] at h₃
  have h₄ := (le_abs_self _).trans h₃
  change (a : ℝ) / b * h (g x.support) + C₁ ≤ u x.support at h₁
  change u x.support ≤ normalizedLogDiscriminant k + count N E v +
    ((a : ℝ) / b - c) * h (g x.support) + C₂ at h₂
  change c * h (g x.support) ≤ count M D (OpenHeight.pushforwardPt g v) +
    (normalizedLogDiscriminant k + C₂ + C₃ - C₁)
  linarith only [h₁, h₂, h₄]

end AbcDConjecture.Vojta.Geometry.Descent
