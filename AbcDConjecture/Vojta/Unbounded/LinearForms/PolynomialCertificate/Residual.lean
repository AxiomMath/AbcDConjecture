/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import AbcDConjecture.ABC.Witt.AxisPowers
import AbcDConjecture.ABC.Witt.Bounds
import AbcDConjecture.ABC.Witt.Energy
import AbcDConjecture.ABC.Witt.Eval
import AbcDConjecture.ABC.Witt.Expand
import AbcDConjecture.ABC.Witt.Ops
import AbcDConjecture.ABC.Witt.WeightsBasic
import AbcDConjecture.ABC.Witt.WeightsSupport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Finsupp.Weight

/-!
# Residuals after shared factors

In a fixed frame, the auxiliary Witt polynomial `f` is evaluated at products of shared factors with
small discrepancies. Its representatives have large powers of the shared-factor base slots and
controlled residual degrees and energy.

Division precedes substitution of digit polynomials, so the digit polynomials need no coprimality
or lower degree hypotheses.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.PolynomialCertificate

open AbcDConjecture.ABC.Witt MvPolynomial

variable {p s : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {α τ : Type} [Fintype τ]

/- `m e j` is the multiplicity for factor label `e` in coordinate `j`. -/
variable {m : τ → α → ℕ}

/-! ## Formal expansion -/

/-- Formal products and discrepancies as arguments of `f`, with factors `τ` and discrepancies `α`.
-/
private def expansion (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (f : WP α s R) :
    WP (τ ⊕ α) s R :=
  waeval (p := p) (fun j => (∏ e, wx (.inl e) ^ m e j) + wx (.inr j)) f

/-- Weight in discrepancies only. -/
private def inc (p : ℕ) : (τ ⊕ α) × Fin s → ℝ :=
  scaledWt p (Sum.elim 0 1)

private def trimmed (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (r : ℝ) (f : WP α s R) :=
  keep (fun I => Finsupp.weight (inc p) I ≤ r) (expansion p m f)

private theorem trimmed_high (r : ℝ) (f : WP α s R) :
    High (inc p) r (expansion p m f - trimmed p m r f) :=
  fun I h => lt_of_not_ge (onSupp_sub_keep _ _ I h)

variable [NeZero s]

private def baseSlot (e : τ) : (τ ⊕ α) × Fin s := (.inl e, 0)

/-- After trimming, divide out prescribed powers of the factor base slots. -/
private def divide (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ)
    (b : τ → ℕ) (r : ℝ) (f : WP α s R) :=
  divAxes (trimmed p m r f) baseSlot b

/-! ## Cost in degree and energy -/

variable {f : WP α s R} {r : ℝ} {b : τ → ℕ}

private theorem degree_divide {k D : ℝ} {t : τ → ℝ}
    (hf : Deg (wt p) D f)
    (hk : 0 ≤ k)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k) :
    Deg (scaledWt p (Sum.elim t (fun _ => k)))
      (k * D - ∑ e, b e * t e) (divide p m b r f) := by
  have h : Deg (scaledWt p (Sum.elim t (fun _ => k))) (k * D) (expansion p m f) := by
    refine Deg.waeval_scaled (v := fun _ => k) (hf.scaled hk) ?_
    intro j
    refine WDeg.add (WDeg.mono ?_ (hcost j)) WDeg.wx_scaled
    exact WDeg.prod fun e _ => WDeg.wx_scaled.pow _
  have h' : Deg (scaledWt p (Sum.elim t (fun _ => k))) (k * D) (trimmed p m r f) :=
    h.keep _
  simpa [divide, baseSlot, scaledWt, wt] using h'.divAxes baseSlot b

private theorem energy_divide [CharP R p] {D : ℝ} (hf : Deg (wt p) D f) :
    Deg (energy p) (((s : ℝ) - 1) * D) (divide p m b r f) := by
  have h : Deg (energy p) (((s : ℝ) - 1) * D) (trimmed p m r f) := by
    apply Deg.keep
    apply hf.to_energy.waeval_energy
    intro j
    refine WEnergy.add ?_ WEnergy.wx
    exact WEnergy.prod fun e _ => WEnergy.wx.pow _
  simpa [divide, baseSlot, energy] using h.divAxes baseSlot b

/-! ## Prescribed powers -/

/-- Hypothesis for producing powers at one factor: after substituting
multiplicities of that factor (plus discrepancies), there is order at
least `d` if the base slot of the factor has order one and discrepancies are
charged at rate `pen` in slot weights. -/
@[expose] public def Detects (p : ℕ) [Fact p.Prime] (f : WP α s R)
    (μ : α → ℕ) (pen d : ℝ) : Prop :=
  ∀ {ι : Type} (w : ι → ℝ) (_hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial ι R))
    (Y Δ : α → W p s (MvPolynomial ι R)),
    Low w 1 (W.base G) → (∀ j, WLow w pen (Δ j)) →
    Low w d (waeval (fun j => G ^ μ j * Y j + Δ j) f)

/-- Detection at rate `pen` and order at least `b e + pen*r` retains every requested positive
factor power `b e` after discrepancies through weight `r`. -/
private theorem extracted {pen : ℝ} (hp : 0 ≤ pen)
    (h : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * r)) :
    (∏ e, X (baseSlot e) ^ b e) * divide p m b r f = trimmed p m r f := by
  classical
  apply prod_mul_divAxes
  · exact fun _ _ hij => Sum.inl.inj (congrArg Prod.fst hij)
  intro I hI e
  obtain hb | hb := Nat.eq_zero_or_pos (b e)
  · exact hb ▸ Nat.zero_le _
  let w : (τ ⊕ α) × Fin s → ℝ := Pi.single (baseSlot e) 1 + pen • inc p
  have hw i : 0 ≤ w i := by
    apply add_nonneg
    · rw [Pi.single_apply]; split <;> simp
    · exact mul_nonneg hp (scaledWt_nonneg p (by rintro (_ | _) <;> simp) i)
  have order : Low w (b e + pen * r) (expansion p m f) := by
    unfold expansion
    simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    refine h e hb w hw _ _ _ ?_ ?_
    · exact Low.X (by simp [w, baseSlot, inc, scaledWt])
    · exact fun j k => Low.X (by simp [w, baseSlot, inc, scaledWt, wt])
  obtain ⟨hI', hinc⟩ := mem_support_keep.mp hI
  have horder : b e + pen * r ≤ Finsupp.weight w I := order I hI'
  unfold w at horder
  rw [weight_add, Finsupp.weight_single_index, nsmul_eq_mul, mul_one, weight_smul] at horder
  exact_mod_cast le_of_add_le_add_right
    (horder.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinc hp)))

/-! ## Specialization -/

variable {σ : Type}

/-- Trimmed jets agree if each discrepancy has positive slot-weight scaling
(slot `j` has weight at least `p ^ j`). -/
private theorem jet_substitute
    (hextract : (∏ e, X (baseSlot e) ^ b e) * divide p m b r f = trimmed p m r f)
    {z : σ → W p s R}
    (g : τ → W p s (WP σ s R)) (Δ : α → W p s (WP σ s R))
    (hΔ : ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j))) :
    Jet z r
      (waeval (fun j => (∏ e, g e ^ m e j) + Δ j) f)
      ((∏ e, W.base (g e) ^ b e) * waeval (Sum.elim g Δ) (divide p m b r f)) := by
  have h1 : waeval (Sum.elim g Δ) (expansion p m f) =
      waeval (fun j => (∏ e, g e ^ m e j) + Δ j) f := by
    rw [expansion, algHom_waeval]
    exact waeval_congr (by simp) _
  have h2 : waeval (Sum.elim g Δ) (trimmed p m r f) =
      (∏ e, W.base (g e) ^ b e) * waeval (Sum.elim g Δ) (divide p m b r f) := by
    simp [← hextract, baseSlot, W.base_apply]
  rw [← h1, ← h2, Jet, ← map_sub, algHom_waeval]
  apply (trimmed_high r f).waeval_scaled
  rintro (e | j)
  · exact WLow.any (wt_nonneg _)
  · exact hΔ j

/-- Obtain a residual with the prescribed weight saving, energy bound, and
jet agreement.

`A` is the tuple of ring polynomials in the given frame. At the evaluation points `A j` is a
product of shared factors with exponents `m · j`. The representative splits these powers between
the ordinary and Witt Taylor variables. -/
public theorem residual [CharP R p] {k D pen : ℝ} {t : τ → ℝ}
    (hf : Deg (wt p) D f)
    (hp : 0 ≤ pen)
    (h : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * r))
    (hk : 0 ≤ k)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k)
    {A : α → MvPolynomial σ (W p s R)} (hA : ∀ j, Deg 1 k (A j))
    {g : τ → MvPolynomial σ (W p s R)} (hg : ∀ e, Deg 1 (t e) (g e)) :
    ∃ ψ : WP σ s R,
      Deg (wt p) (k * D - ∑ e, b e * t e) ψ ∧
      Deg (energy p) (((s : ℝ) - 1) * D) ψ ∧
      ∀ z : σ → W p s R,
        (∀ j, eval z (A j) = ∏ e, eval z (g e) ^ m e j) →
        Jet z r (waeval (fun j => expandW (A j)) f)
          ((∏ e, W.base (expandW (g e)) ^ b e) * ψ) := by
  let diff j := A j - ∏ e, g e ^ m e j
  have hd j : Deg 1 k (diff j) :=
    (hA j).sub ((Deg.prod fun e _ => (hg e).pow _).mono (hcost j))
  refine ⟨waeval (Sum.elim (fun e => expandW (g e)) (fun j => expandW (diff j)))
    (divide p m b r f), ?_, ?_, ?_⟩
  · apply (degree_divide hf hk hcost).waeval_scaled
    rintro (e | j)
    · exact (hg e).expandW
    · exact (hd j).expandW
  · apply (energy_divide hf).waeval_energy
    rintro (_ | _) <;> exact WEnergy.expandW _
  · intro z hz
    have hΔ j : WLow (wt p) 1 (W.map (shift z) (expandW (diff j))) :=
      WLow.expandW_shift (by simp [diff, hz])
    simpa [diff] using
      jet_substitute (extracted hp h) (fun e => expandW (g e)) _ hΔ

end AbcDConjecture.Vojta.Unbounded.LinearForms.PolynomialCertificate
