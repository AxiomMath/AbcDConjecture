/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Cost.Scene
public import AbcDConjecture.ABC.Cost.TailCuts
public import AbcDConjecture.ABC.Cost.UpperDefs
public import AbcDConjecture.Transcendence.Tensor.Layout
public import AbcDConjecture.Transcendence.Tensor.Price
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.SetTheory.Cardinal.NatCard
import AbcDConjecture.ABC.Cost.UpperBasic
import AbcDConjecture.ABC.Cost.UpperMatrix
import AbcDConjecture.Transcendence.Tensor.Flat.Defs
import AbcDConjecture.Transcendence.Tensor.Flat.Geometry
import AbcDConjecture.Transcendence.Tensor.Layout.Basic
import AbcDConjecture.Transcendence.Tensor.Layout.Restrictions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Basic

/-!
# Rectangle estimate from two ranks

The placement with packet legs at the bottom corners of the unit-width rectangle and transport legs
at the top corners is the midpoint of a horizontal and a vertical two-point placement. The upper
price is bounded by the corresponding two flattening ranks, a constant midpoint overhead, and the
cost of moving the packet legs outward to `A` and `T`.
-/

noncomputable section

namespace AbcDConjecture.ABC.Cost.UpperPrice

open AbcDConjecture.Transcendence.Tensor
open Scene (pt)
open Real (exp log)

variable {A L M T F : Type}

private abbrev quad {S : Type} (a l m t : S) : Layout S (A × L × M × T) :=
  (Layout.atom a _).prod ((Layout.atom l _).prod ((Layout.atom m _).prod (.atom t _)))

private theorem map_quad {S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t : Layout S (A × L × M × T)).map f =
      quad (f a) (f l) (f m) (f t) := by
  simp only [quad, Layout.map_prod, Layout.map_atom]

variable [Field F] (R : UpperPrice F)

include R

/-- Horizontal collapse has price bounded by the hcut rank. -/
private theorem cheap_horizontal [Fintype A] [Fintype L] [Finite M] [Finite T]
    (x y : Plane) {Z : A × L × M × T → F} {h : ℝ} (hh : (hcut Z).rank ≤ exp h) :
    R.Cheap (quad x x y y) Z (dist y x * h) := by
  let := Fintype.ofFinite M
  let := Fintype.ofFinite T
  refine (R.matrix_of_rank_le y x hh).of_pull
    (fun (a, l, m, t) => ((m, t), (a, l))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.2.1 e) (r.2.2.2 e), fun e => Prod.ext (r.1 e) (r.2.1 e)⟩

/-- Vertical collapse has price bounded by the vcut rank. -/
private theorem cheap_vertical [Fintype A] [Finite L] [Finite M] [Fintype T]
    (x y : Plane) {Z : A × L × M × T → F} {v : ℝ} (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad x y y x) Z (dist y x * v) := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite M
  refine (R.matrix_of_rank_le y x hv).of_pull
    (fun (a, l, m, t) => ((l, m), (a, t))) ?_ (fun _ => rfl)
  intro _ _ _ r
  exact ⟨fun e => Prod.ext (r.2.1 e) (r.2.2.1 e), fun e => Prod.ext (r.1 e) (r.2.2.2 e)⟩

/-- Midpoint step on the rectangle itself. We take nonnegative height here. -/
private theorem cheap_mid [Fintype A] [Fintype L] [Finite M] [Fintype T]
    (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad s.L0 s.L s.M s.M0) Z (h + s.t * v + log 2) := by
  let layout : Layout (ℝ × ℝ) (A × L × M × T) :=
    quad (0, 0) (0, s.t) (1, s.t) (1, 0)
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2 * z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt 0 (2 * z.2)
  have dx : dist (pt 2 0) (pt 0 0) = 2 := by
    rw [dist_comm, Scene.dist_pt]
    simp
  have dy : dist (pt 0 (2 * s.t)) (pt 0 0) = 2 * s.t := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by positivity : 0 ≤ 2 * s.t)
  have horiz_layout : layout.map horizontal =
      quad (pt 0 0) (pt 0 0) (pt 2 0) (pt 2 0) := by
    simp only [layout, map_quad, horizontal, mul_zero, mul_one]
  have horiz : R.Cheap (layout.map horizontal) Z (2 * h) := by
    simpa only [horiz_layout, dx] using cheap_horizontal R (pt 0 0) (pt 2 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2 * s.t * v) := by
    simpa only [layout, map_quad, vertical, mul_zero, dy] using
      cheap_vertical R (pt 0 0) (pt 0 (2 * s.t)) hv
  let sites : Finset Plane := {pt 2 0, pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites : Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2 := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2 : ℝ)⁻¹ • vertical + (2 : ℝ)⁻¹ • horizontal) (x, y) = pt x y := by
    ext i
    fin_cases i <;> simp [horizontal, vertical, Scene.pt]
  rw [width] at middle
  simp only [layout, map_quad, point] at middle
  exact middle.mono (by linarith only)

private theorem move [Finite A] [Finite L] [Finite M] [Finite T]
    {a l m t : Plane} (a' t' : Plane) {Z : A × L × M × T → F} {b : ℝ}
    (hc : R.Cheap (quad a l m t) Z b) :
    R.Cheap (quad a' l m t') Z
      (b + (dist a a' * log (Nat.card A) + dist t t' * log (Nat.card T))) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite T
  -- Tensor with wires a-a' and t-t'; sum the shared packet indices at
  -- their old positions, exposing them at the outer ends of the wires.
  refine (hc.tmul ((R.wire a a' A).tmul (R.wire t t' T))).of_pull_contract
    ((Layout.atom a A).prod (.atom t T))
    (fun ((i', x, y, j'), (i, j)) => ((i, x, y, j), (i, i'), (j, j'))) (fun _ => 1)
    ?_ (Layout.pure_const ..) ?_
  · intro _ _ _ h
    exact ⟨⟨h.2.1, h.1.2.1, h.1.2.2.1, h.2.2⟩, ⟨h.2.1, h.1.1⟩, h.2.2, h.1.2.2.2⟩
  · rintro ⟨i, x, y, j⟩
    classical
    simp [Fintype.sum_prod_type, AbcDConjecture.Transcendence.Tensor.wire]

/-- Rectangle inequality including outward motions along the bottom row. -/
public theorem cheap_rectangle [Fintype A] [Fintype L] [Finite M] [Fintype T]
    (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w) (hn : Nat.card (A × L × M × T) ≤ n)
    {Z : A × L × M × T → F} {h v : ℝ}
    (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap
      ((Layout.atom s.A A).prod
        ((Layout.atom s.L L).prod ((Layout.atom s.M M).prod (.atom s.T T))))
      Z (h + s.t * v + log 2 + (log (Fintype.card A) + s.g * log (Fintype.card T))) := by
  have hc := cheap_mid R s ht mid hw hn hh hv
  simpa only [dist_comm s.L0 s.A, s.dist_AL0, s.dist_M0T, one_mul,
    Nat.card_eq_fintype_card] using move R s.A s.T hc

end AbcDConjecture.ABC.Cost.UpperPrice
