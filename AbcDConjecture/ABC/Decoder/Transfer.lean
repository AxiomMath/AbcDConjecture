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
public import AbcDConjecture.ABC.Decoder.JetDecode
public import AbcDConjecture.ABC.Decoder.Orbit
public import AbcDConjecture.ABC.Decoder.SlotDefs
public import AbcDConjecture.ABC.Polar.Statement
public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Witt.Weight
import AbcDConjecture.ABC.Decoder.Inflate
import AbcDConjecture.ABC.Witt.Eval
import AbcDConjecture.ABC.Witt.WeightsBasic
import AbcDConjecture.ABC.Witt.WeightsSubst
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Transfer polarized certificates to a product of orbits

The transfer operator `T` first polarizes (channels encoded by `A`),
then substitutes for each channel the central vector after undoing
the mask (`Orbit.center`). It is linear and preserves constants.
It carries jet vanishing at the input to the degree and order
bounds needed for `readJets`.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC.Decoder

open AbcDConjecture.ABC.Witt MvPolynomial Polar

variable {n p s q : ℕ} [Fact p.Prime]

local notation "Out" => MvPolynomial (Fin n × Slot s) (ZMod p)
local notation "WC" => W p s (MvPolynomial (Slot s) (ZMod p))

private def combine (θ : Fin n → WC) (i : Fin n) : W p s Out :=
  W.map (rename (Prod.mk i)) (θ i)

private theorem combine_deg (θ : Fin n → WC) (hθ : ∀ i, WDeg (carnot p) s (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {d : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) d f) :
    Deg (channelWt p i) (s * d) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg s)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])

private theorem combine_subst (θ : Fin n → WC)
    (c : Fin n → Slot s → MvPolynomial (Slot s) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]

variable [NeZero s]

private theorem combine_high (o : Orbit p s) (g : Fin n → G s ℤ)
    (θ : Fin n → WC) (y : Fin n → ℤ)
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = y i + centerVar p s)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet (fun i => (y i : W p s (ZMod p))) r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p s)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift (fun i => (y i : W p s (ZMod p))) f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add, map_intCast]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl

variable {σ : Type} [Fintype σ] {D : ℝ}

/-- Transfer operator: once the masks are fixed there is a single
constant-preserving linear substitution (not necessarily multiplicative)
for all integer input tuples. It carries a vanishing jet through any
radius into the corresponding residual condition. -/
theorem exists_transfer
    (o : Orbit p s) (mask : Fin n → G s ℤ)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ) ^ (s - 1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] Out, T 1 = 1 ∧
      ∀ (z : σ → ℤ) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet (fun i => (z i : W p s (ZMod p))) r f 0 →
        Residual q o (fun i => mask i * central s (∑ x, A i x * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    exact (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono (le_of_eq (by ring))
  · refine combine_high _ _ θ (fun i => ∑ x, A i x * z x) (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)

end AbcDConjecture.ABC.Decoder
