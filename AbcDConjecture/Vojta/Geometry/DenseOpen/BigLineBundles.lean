/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.DenseOpen.ChartPadding
public import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
public import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations

/-!
# Budget padding via big lines

For a log-general-type target and a big source line, a Jacobian-weighted tensor bound gives a
twisted tensor. The comparison uses rational sections and does not require metric comparisons or
slope stability.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter Topology AbcDConjecture
open AbcDConjecture.Transcendence.LineBundle

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.ChartTransfer

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

/-- A big line absorbs arbitrary finite sets in sufficiently high powers,
even with a fixed twist. -/
lemma big_clears [CompactSpace X] [QuasiSeparatedSpace X]
    {K : X.Line} (hK : Big K) (M : X.Line) (s : Set X.functionField) (hs : s.Finite) :
    ∀ᶠ L : ℕ in atTop, ∃ t : X.functionField, t ≠ 0 ∧
      ∀ x, ∀ d ∈ s, (K ^ L * M).Regular x (t * d) := by
  filter_upwards [hK.eventually_ratios M hs] with L hL
  obtain ⟨t, -, hne, ht⟩ := hL
  refine ⟨X.atGen t, hne, fun x d hd => ?_⟩
  obtain ⟨u, hu, e⟩ := ht d hd
  rw [mul_comm _ d, ← e]
  exact (hu x).regular

lemma exists_padding [CompactSpace X] [QuasiSeparatedSpace X]
    {K : X.Line} (hK : Big K) (M : X.Line) (s : Finset X.functionField)
    {c : X.functionField} (hc : c ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∃ p, Padding K M s c L p := by
  obtain ⟨L, hL, t, hne, ht⟩ := ((eventually_gt_atTop 0).and
    (big_clears hK M _ (s.finite_toSet.insert 1))).exists
  refine ⟨L, hL, t / c^L, div_ne_zero hne (pow_ne_zero _ hc), ?_⟩
  rintro x a ⟨u, hu, e⟩ d hd
  have h := ((hu.regular_inv (Pi.isUnit_iff.mp u.isUnit x)).pow L).mul (ht x d hd)
  rw [inv_pow, inv_mul_cancel_left, e] at h
  rwa [show t / c^L * d / a^L = ((c * a)⁻¹)^L * (t * d) by
    simp only [div_eq_mul_inv, ← inv_pow, mul_inv, mul_pow]; ac_rfl]

/-! ## From a supplied tensor to a twisted tensor -/

section

open WittTransfer MvPolynomial

variable {k F I A J : Type} [Field k] [Field F] [Algebra k F]
  [Fintype I] [DecidableEq I] [Fintype J]
  [Algebra k Y.functionField]
  {Z : TargetData k F I A} {S : Finset F} {v : Eval k F Y.functionField}
  {b : Module.Basis J Y.functionField Ω[Y.functionField⁄k]}

variable {L : ℕ}

lemma supply_padding [CompactSpace Y] [QuasiSeparatedSpace Y]
    {B : Type} {c : B → Chart k Y.functionField J} {m : ∀ i, Mark Z S v (c i)}
    {N : ℕ} (hsup : Supply L N b c m)
    {H : Y.Line} (hH : Big H) {q : Y.functionField} (hq : q ≠ 0) :
    ∃ (T : ℕ) (Slots : Type) (_ : Fintype Slots) (P : MvPolynomial (Slots × J) Y.functionField),
      P ≠ 0 ∧ P.totalDegree < (N + 1) * T ∧
      ∀ y i, Paid H L q y (c i) (m i) →
        ∀ d, (inBasis b (c i).b P).coeff d / H.coeff y ^ T ∈ Y.fnLocal y := by
  obtain ⟨s, hs⟩ := hsup
  obtain ⟨T₀, h⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and
    (big_clears hH 1 _ s.finite_toSet))
  obtain ⟨T, hle, Slots, _, P, hP, hd, hc⟩ := hs T₀
  obtain ⟨hpos, t, ht, hclr⟩ := h T hle
  refine ⟨T, Slots, ‹_›, (t * q^T) • P, smul_ne_zero (mul_ne_zero ht (pow_ne_zero _ hq)) hP,
    lt_of_le_of_lt ((totalDegree_smul_le _ _).trans hd) (by rw [add_mul, one_mul]; omega), ?_⟩
  rintro y i ⟨hR, hne, hr⟩ d
  rw [Regular, coeff_inv, coeff_pow] at hr
  refine coeff_budget _ _ hR _ _ _ _ _ _ (H.coeff_ne_zero _) hne hr ?_ _ _ _ (hc i d)
  simpa only [mul_one, Regular, coeff_pow] using hclr y

end

end AbcDConjecture.Vojta.Geometry.DenseOpen.ChartTransfer
