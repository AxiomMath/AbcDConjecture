/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic

/-!
# Scale of the finite obstruction

A single master scale fixes the parameters of the finite obstruction. The number of channels
can be arbitrarily large for a fixed master scale.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.ABC

/-- Master scale `S` and number of channels `n`. -/
structure Scale where
  /-- Upper bound on initial parameters such as Witt length. -/
  S : ℝ
  /-- The master scale is at least `10 ^ 10`. -/
  hS : 10 ^ 10 ≤ S
  /-- Number of channels. -/
  n : ℕ
  /-- There is at least one channel. -/
  hn : 1 ≤ n

namespace Scale

variable (σ : Scale)

/-- Certificate degree factor. -/
def Cstar : ℝ := σ.S ^ 2

/-- Jet radius factor. -/
def rho : ℝ := 1 / σ.S ^ 3

/-- Local saving factor. -/
def zeta : ℝ := 1 / σ.S

/-- Input mask budget. -/
def B : ℝ := σ.S ^ 200

/-- Upper bound on the number of tests in activation. -/
def mstar : ℕ := ⌈Real.exp (100 * σ.n * σ.B)⌉₊

/-- Required separation of heights. -/
def separation : ℝ := 1 + 64 * σ.mstar / σ.zeta

/-- List length. -/
def N : ℕ := ⌈Real.exp (1000 * σ.n * σ.B)⌉₊

/-- Degree per-channel conversion (polarization). -/
def gamma : ℝ := 1 / σ.S ^ 3

/-- Packet aperture. -/
def a : ℝ := 1 / σ.S ^ 7

/-- Tolerated fraction of unrestricted channels. -/
def beta : ℝ := 1 / σ.S ^ 10

/-- Initial leakage exponent. -/
def lam : ℝ := 1 / σ.S ^ 5

/-- Follow-on leakage exponent. -/
def kappa : ℝ := σ.S ^ 11

/-- Output mask budget multiplier. -/
def cmask : ℝ := σ.S ^ 20

end Scale
end AbcDConjecture.ABC
