/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Assembly.Network
public import AbcDConjecture.ABC.Assembly.Plan
public import AbcDConjecture.ABC.Cost.TailSplit
public import AbcDConjecture.ABC.Decoder.GroupDefs
public import AbcDConjecture.ABC.Decoder.Packet
public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.ABC.Seed
public import AbcDConjecture.ABC.Transport.BoxSpec
public import AbcDConjecture.ABC.Transport.Core
public import AbcDConjecture.ABC.Transport.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
import AbcDConjecture.ABC.Assembly.Estimates
import AbcDConjecture.ABC.Transport.Good
import AbcDConjecture.ABC.Transport.Matrix
import AbcDConjecture.Transcendence.MatrixApprox.Basic
import AbcDConjecture.Transcendence.MatrixApprox.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.Filter.Basic

/-!
# Discrepancy under transport with a common initial matrix

The propagated errors from the common initial transport matrix remain low rank even when stacked
for all labels. The masks in both stages are integral.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC.Assembly

open Decoder Transport Cost Filter Real
open AbcDConjecture.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

namespace Network

variable {σ : Scale} {seed : Seed σ} {r : Plan seed} {q : ℕ}
    {P : PacketSys (G seed.s ℤ)} (net : Network r q P)

/-- Composed transport. -/
def R (i : Fin σ.N) (j : Fin σ.n) : Matrix net.D net.D ℤ :=
  net.leg i j * net.via

theorem det_ne (i j) : (net.R i j).det ≠ 0 := by
  rw [R, Matrix.det_mul]
  exact mul_ne_zero (net.leg_good i j).det_ne net.via_good.det_ne

theorem small {T : ℕ} (f : Fits σ T q) (i j y x) :
    |(net.R i j y x : ℝ)| ≤ exp (σ.zeta * (T * seed.H i) / (4 * σ.n)) :=
  (((net.leg_good i j).row.mul net.via_good.row).mono (r.height f i)).entry_le y x

end Network

/-- Split the transport error of a composition with a common initial transport. -/
theorem split_of_composition {σ : Scale} {M D I : Type}
    [Monoid M] [Fintype D] [Finite I]
    {P : PacketSys M}
    {x y : D → M} {z : I → Fin σ.n → D → M}
    {via : Matrix D D ℤ} {leg : I → Fin σ.n → Matrix D D ℤ}
    {h : ℝ} {h' : I → Fin σ.n → ℝ}
    (via_good : Good P x y via h (exp (-σ.lam * σ.B)))
    (leg_good : ∀ i j, Good P y (z i j) (leg i j) (h' i j) (exp (-σ.kappa * σ.B))) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ x)
          ((P p).F ∘ z i j)
          (red p (leg i j * via))) := by
  filter_upwards [via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (leg_good i j).eventually_leaks] with p hv hl
  intro inst j
  let mid := (P p).F ∘ y
  let δ := discrepancy ((P p).F ∘ x) mid (red p via)
  let δ' (i : I) := discrepancy mid
    ((P p).F ∘ z i j)
    (red p (leg i j))
  let L (i : I) := red p (leg i j) ⊗ₖ (1 : Matrix (P p).V (P p).V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (red p via ⊗ₖ (1 : Matrix (P p).B (P p).B (ZMod p)))),
    ?_, ?_, ?_⟩
  · intro i
    simp only [red_mul]
    exact discrepancy_mul _ mid _ _ _
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left (@hv inst) _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (hl i j) _

/-- Eventual splitting of transport errors. -/
theorem Network.split {σ : Scale} {seed : Seed σ} {r : Plan seed} {q : ℕ}
    {P : PacketSys (G seed.s ℤ)} (net : Network r q P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => (net.minus x).val))
          ((P p).F ∘ (fun x => (net.plus x).val * central seed.s (r.y i j)))
          (red p (net.R i j))) :=
  split_of_composition net.via_good net.leg_good

end AbcDConjecture.ABC.Assembly
