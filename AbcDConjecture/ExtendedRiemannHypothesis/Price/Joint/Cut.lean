/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Tensor.Layout
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
import AbcDConjecture.ExtendedRiemannHypothesis.Price.Joint.Exterior
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two-crossing decomposition with opposite slopes

The tensor decomposes into two terms with cut bounds (`HasCut`) at slopes `c` and `-c`, after
flipping the two ends in the second term.
-/

namespace AbcDConjecture.ExtendedRiemannHypothesis.Price.Joint

open AbcDConjecture.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]

@[expose] public section

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

The size bound is `d * (log (Nat.card B) - log (Nat.card R)) ≤ c`. -/
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i, y), s, t) = ∑ j, T (j, y) * (∑ k, f i s k * g j t k)

/-- Swap the legs of the additional wire. -/
def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1, z.2.swap)

end

variable (v : AbsoluteValue K ℝ)

private lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b + 1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

private lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b + 1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

/-- The two terms sum to `T` times an extra wire. Each term has
an integral cut diagram; in one, the two legs of the extra wire are
swapped. -/
public theorem cut [Nonempty A] (T : A × Y → K) {d c : ℝ}
    (h : |c| < d * log (Nat.card A)) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d c ∧ HasCut v T V d (-c) := by
  classical
  rw [Nat.card_eq_fintype_card] at h
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  obtain ⟨b, hb, h₁, h₂⟩ := exists_level Q Fintype.card_pos h
  have nonempty_level {k : ℕ} (hk : k ≤ Q) : Nonempty (Level Q k) :=
    Set.powersetCard.nonempty_iff.mpr (by simpa [ENat.card_eq_coe_fintype_card] using hk)
  let R := Level Q (b + 1)
  let U : (A × Y) × (R × R) → K := fun ((i, y), s, t) =>
    ∑ j, T (j, y) * (contract (b := b + 1) K (e j) * create (b := b + 1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i, y), s, t) =>
    ∑ j, T (j, y) * (create (b := b) K (e i) * contract (b := b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i, y⟩, s, t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b + 2), inferInstance, nonempty_level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₁, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j, y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), h₂, fun _ _ _ _ => rfl⟩

end AbcDConjecture.ExtendedRiemannHypothesis.Price.Joint
