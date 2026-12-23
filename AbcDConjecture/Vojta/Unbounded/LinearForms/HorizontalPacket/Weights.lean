/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.GroupDefs
public import AbcDConjecture.ABC.Decoder.OrbitNormal
public import AbcDConjecture.ABC.Decoder.Root
public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Ops
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight
public import AbcDConjecture.LinearAlgebra.Unitriangular.Basic
public import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Coordinates
public import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Cosets
public import AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import AbcDConjecture.ABC.Decoder.Group
import AbcDConjecture.ABC.Witt.WeightsBasic
import Mathlib.Tactic.NormNum.Basic

/-!
# Weight estimates for the normal form

The entries are Witt vectors over a weighted polynomial ring. The normal form satisfies two kinds
of estimates:

* upper bounds (Carnot degree), depending on the step;
* lower bounds (small weight), independent of step; preserved even by
  conjugation with arbitrary matrices, assuming nonnegative weights.

Both estimates for the normal form follow from a single recursion in
the step, allowing signed weights.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm

open AbcDConjecture.LinearAlgebra MvPolynomial AbcDConjecture.ABC.Witt
open AbcDConjecture.ABC.Decoder hiding Slot smallWt carnot
open AbcDConjecture.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi)

variable {σ R : Type*} [CommRing R]
variable {p d s : ℕ} [Fact p.Prime]

/-- In step `n`, slot `j`: degree ≤ `D n p^j`. -/
def HasDegree (w : σ → ℝ) (D : ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WDeg w (D * r.step) (entry g r)

/-- In each step, slot `j`: every monomial has weight ≥ `p^j`.
The matrix acts as an infinitesimal increment. -/
def IsSmall (w : σ → ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WLow w 1 (entry g r)

variable {B : Shape d s} {D : ℝ} {w : σ → ℝ} {g h : G d (W p s (MvPolynomial σ R))}

/-- Normalizing preserves upper degree bounds superadditive on roots. -/
theorem degree_N {e : Root d → ℝ}
    (hg : ∀ r, WDeg w (e r) (entry g r))
    (hd : ∀ (r : Root d) k, e (r.left k) + e (r.right k) ≤ e r) :
    ∀ r, WDeg w (e r) (entry (N B g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (e r) (splice B g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _

theorem HasDegree.normal (hg : HasDegree w D g) : HasDegree w D (N B g) := by
  apply degree_N hg
  intro r k
  rw [← mul_add, ← Nat.cast_add, r.step_add]

theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N B g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num

variable {x : Slot B → MvPolynomial σ R}

/-! ## Carnot degree -/

theorem HasDegree.mul (hg : HasDegree w D g) (hh : HasDegree w D h) :
    HasDegree w D (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add, mul_add]
  exact (hg _).mul (hh _)

theorem HasDegree.onSlot (hg : HasDegree w D g) (v : Slot B) :
    Deg w (D * carnot p v) (coords B g v) := by
  simpa only [mul_assoc, carnot, coords, smallWt] using hg v.root v.idx

theorem hasDegree_cell (hx : ∀ v, Deg w (D * carnot p v) (x v)) :
    HasDegree w D (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => simpa only [mul_assoc, carnot, smallWt] using hx ⟨r, j, h⟩
  · exact Deg.zero

/-! ## Small weight -/

theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)

theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot B) :
    Low w (smallWt p v) (coords B g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx

theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero

/-- Ideal characterizing smallness by triviality in the quotient. -/
def smallIdeal (hw : ∀ i, 0 ≤ w i) : Ideal (W p s (MvPolynomial σ R)) where
  carrier := {y | WLow w 1 y}
  add_mem' := WLow.add
  zero_mem' := WLow.zero
  smul_mem' := by
    intro x y hy
    change WLow w 1 (x * y)
    rw [← zero_add (1 : ℝ)]
    exact (WLow.any hw).mul hy

theorem small_iff (hw : ∀ i, 0 ≤ w i) :
    IsSmall w g ↔ Unitriangular.map (Ideal.Quotient.mk (smallIdeal hw)) g = 1 := by
  constructor
  · intro ha
    apply entry_ext
    intro r
    rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
    exact ha r
  · intro ha r
    change entry g r ∈ smallIdeal hw
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]

theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G d (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  rw [small_iff hw, map_mul, map_mul, map_inv, (small_iff hw).mp hg, mul_one, mul_inv_cancel]

end AbcDConjecture.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
