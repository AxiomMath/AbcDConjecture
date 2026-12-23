/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Transcendence.Arith.Place.Value
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Geometry.Scheme.Separated
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Ring

/-!
# Contact with the boundary of a counting model

Properness extends a point to the valuation ring at a good prime. The extension is unique, so
contact is equivalent to its closed point landing in the closure of the boundary. The truncated
count is the weighted sum of the corresponding local counts.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsDedekindDomain NumberField
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta

namespace Geometry

/-- A point on a proper scheme over an affine base extends uniquely to a valuation ring when its
base coordinates lie in that valuation ring. -/
lemma extends_affine {X : Scheme.{0}} {A E : Type} [CommRing A] [Field E]
    (R : ValuationSubring E) (p : X ⟶ Spec (.of A)) [IsProper p] (x : Spec (.of E) ⟶ X)
    (h : ∀ a, (Spec.preimage (x ≫ p)).hom a ∈ R) :
    ∃! y : Spec (.of R) ⟶ X, Spec.map (CommRingCat.ofHom R.subtype) ≫ y = x := by
  let φ : A →+* R := (Spec.preimage (x ≫ p)).hom.codRestrict R h
  have hs : x ≫ p = Spec.map (CommRingCat.ofHom R.subtype) ≫ Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp]
    exact (Spec.map_preimage _).symm
  let sq : ValuativeCommSq p :=
    { R := R
      K := E
      i₁ := x
      i₂ := Spec.map (CommRingCat.ofHom φ)
      commSq := ⟨hs⟩ }
  have hp : IsProper p := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion p := hp.1.1.1
  have := hv.existence sq
  have hsep : X.IsSeparated := sep_of_sep p
  refine ⟨sq.commSq.lift, sq.commSq.fac_left, fun y hy => ?_⟩
  exact pt_unique R.subtype Subtype.val_injective (hy.trans sq.commSq.fac_left.symm)

end Geometry

namespace CountingModel

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
variable {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} (M : CountingModel π)

omit [NumberField F] in
/-- The base coordinates of the generic point of the model are the images of the `S₀`-integers
in the field of values. -/
lemma base_j (x : Pt π F) (a : (M.S₀ : Set (HeightOneSpectrum (𝓞 k))).integer k) :
    (Spec.preimage ((x.val ≫ M.j) ≫ M.model)).hom a = algebraMap k F (a : k) := by
  rw [Category.assoc, M.genericFibre.w, ← Category.assoc, x.property, ← Spec.map_comp,
    Spec.preimage_map]
  rfl

/-- A point extends uniquely to the valuation ring at each good prime. -/
lemma extension (x : Pt π F) {w : FinPlace F} (hw : Good M w) :
    ∃! y : Spec (.of (w.valuation F).valuationSubring) ⟶ M.Y,
      Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ y = x.val ≫ M.j := by
  let := M.proper
  refine Geometry.extends_affine (w.valuation F).valuationSubring M.model (x.val ≫ M.j) ?_
  intro a
  have hv : w.comap (algebraMap k F) ∉ (M.S₀ : Set (HeightOneSpectrum (𝓞 k))) := by
    intro h
    exact hw _ h (FinPlace.comap_asIdeal _ _).symm
  rw [M.base_j, Valuation.mem_valuationSubring_iff, ← FinPlace.abv_le_one_iff,
    ← FinPlace.abv_comap, FinPlace.abv_le_one_iff]
  exact Set.integer_valuation_le_one _ _ a hv

/-- At a good prime, contact can be tested on any extension of the point. -/
lemma contact_iff (D : Set X) (x : Pt π F) {w : FinPlace F} (hw : Good M w)
    (y : Spec (.of (w.valuation F).valuationSubring) ⟶ M.Y)
    (hy : Spec.map (CommRingCat.ofHom (w.valuation F).valuationSubring.subtype) ≫ y = x.val ≫ M.j) :
    Hit M D x w ↔ y (IsLocalRing.closedPoint _) ∈ closure (M.j '' D) := by
  refine ⟨?_, fun h => ⟨hw, y, hy, h⟩⟩
  rintro ⟨-, z, hz, e⟩
  rwa [(M.extension x hw).unique hy hz]

/-- The generic fibre is a preimmersion in the model. -/
lemma preimmersion : IsPreimmersion M.j := by
  refine MorphismProperty.of_isPullback (P := @IsPreimmersion) M.genericFibre.flip ?_
  exact IsPreimmersion.of_isLocalization (S := k)
    (nonZeroDivisors ((M.S₀ : Set (HeightOneSpectrum (𝓞 k))).integer k))

/-- The closure of a closed boundary in the model recovers the boundary on the generic fibre. -/
lemma preimage_boundary (D : Set X) (hD : IsClosed D) : M.j ⁻¹' closure (M.j '' D) = D := by
  let := M.preimmersion
  rw [← M.j.isEmbedding.isInducing.closure_eq_preimage_closure_image, hD.closure_eq]

variable (D : Set X) (x : Pt π F)

open Classical in
/-- Local contact count normalized for weighting by the local degree. -/
def localCount (v : Place F) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin w => if Hit M D x w then Real.log (FinPlace.step w) else 0

/-- The local contact count is nonnegative. -/
lemma localCount_nonneg (v : Place F) : 0 ≤ M.localCount D x v := by
  classical
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    unfold localCount
    exact ite_nonneg (Real.log_nonneg (FinPlace.one_lt_step w).le) le_rfl

/-- The truncated count is the sum of the local counts with the normalized place weights. -/
lemma count_eq_mean : count M D x = ∑ᶠ v : Place F, v.weight * M.localCount D x v := by
  classical
  let f := fun v : Place F => v.weight * M.localCount D x v
  have hsum : count M D x = ∑ᶠ w, f (Place.fin w) := by
    rw [count, div_eq_mul_inv, finsum_mul]
    refine finsum_congr fun w => ?_
    unfold f
    by_cases h : Hit M D x w
    · simp only [h, ite_true, localCount, logAbsoluteNorm, ← FinPlace.step_pow_deg w, Real.log_pow,
        Place.weight, Place.deg_fin]
      ring
    · simp [h, localCount]
  rw [hsum, ← finsum_mem_range (g := Place.fin) (f := f) (fun _ _ => Place.fin.inj)]
  refine finsum_congr fun v => ?_
  cases v <;> simp [f, localCount]

/-- The truncated count is nonnegative. -/
lemma count_nonneg : 0 ≤ count M D x := by
  rw [M.count_eq_mean]
  exact finsum_nonneg fun v => mul_nonneg v.weight_pos.le (M.localCount_nonneg D x v)

/-- There is no contact with the empty boundary. -/
lemma count_empty : count M ∅ x = 0 := by
  simp [count, Hit]

end CountingModel

end AbcDConjecture.Vojta
