/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Scale
public import AbcDConjecture.Transcendence.Arith.Gauge.NF

/-!
# Probe matrices for the finite obstruction

A saving witness is finitely supported and has negative weighted mean, bounded above by minus the
saving fraction times the height. At each place there is a probe alternative whose entrywise
logarithmic norm is at most the local bound.

`LooseProbeData` allows an arbitrary set of labels. On an ordered list, `Wins` imposes saving and
height separation at one label, and `ProbeData` requires both at every label.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.ABC
open NumberField
open AbcDConjecture.Transcendence.Arith

/--
Integral probe matrices indexed by a label and an alternative, with common dimensions and pairwise
row separation between the distinguished alternative and the others.
-/
structure LooseProbeData (K : Type) [Field K] [NumberField K] (σ : Scale)
    (Label : Type := Fin σ.N) where
  /-- Probe row index. -/
  Row : Type
  /-- Probe column index. -/
  Col : Type
  /-- Set of alternatives. -/
  Alt : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [altFin : Fintype Alt]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [altDec : DecidableEq Alt]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  [altNe : Nonempty Alt]
  /-- Distinguished probe number 1. -/
  first : Alt
  another : ∃ l : Alt, l ≠ first
  halt : Fintype.card Alt ≤ σ.S
  /-- Scaled heights (`T * H i` in the construction). -/
  h : Label → ℝ
  h_pos : ∀ i, 0 < h i
  /-- Probe matrices. -/
  probe : Label → Alt → Matrix Row Col (𝓞 K)
  upper : ∀ i l (v : Place K) r c,
    v.abv (probe i l r c : K) ≤ Real.exp (Gauge.arch v (3 * h i))
  disjoint : ∀ i l, l ≠ first → ∀ r c, probe i first r c ≠ 0 →
    ∀ c', probe i l r c' = 0
  aspect : Real.log (Fintype.card Row) ≤ σ.n + Real.log (Fintype.card Col)

attribute [instance] LooseProbeData.rowFin LooseProbeData.colFin LooseProbeData.altFin
  LooseProbeData.rowDec LooseProbeData.colDec LooseProbeData.altDec
  LooseProbeData.rowNe LooseProbeData.colNe LooseProbeData.altNe

variable {K : Type} [Field K] [NumberField K] {σ : Scale} {L L' : Type}

/--
A finitely supported bound on a small alternative at each place, with weighted mean at most
`-σ.zeta * d.h i`.
-/
def LooseProbeData.Saves (d : LooseProbeData K σ L) (i : L) : Prop :=
  ∃ f : Place K → ℝ, Gauge.Light f ∧
    Gauge.mean f ≤ -σ.zeta * d.h i ∧
    ∀ v, ∃ l, ∀ r c, v.abv (d.probe i l r c : K) ≤ Real.exp (f v)

/-- Height separation from predecessors, and saving, at label `i`. -/
structure LooseProbeData.Wins (d : LooseProbeData K σ) (i : Fin σ.N) : Prop where
  sep : ∀ j, j < i → σ.separation * d.h j ≤ d.h i
  saving : d.Saves i

/-- Probe matrices with separation in height between ordered labels and saving at every label. -/
structure ProbeData (K : Type) [Field K] [NumberField K] (σ : Scale) extends
    LooseProbeData K σ where
  h_sep : ∀ i j, i < j → σ.separation * h i ≤ h j
  saving : ∀ i, toLooseProbeData.Saves i

theorem ProbeData.wins (d : ProbeData K σ) (i : Fin σ.N) : d.Wins i where
  sep j := d.h_sep j i
  saving := d.saving i

end AbcDConjecture.ABC
