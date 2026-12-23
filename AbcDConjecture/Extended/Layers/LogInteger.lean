/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Transcendence.Arith.Adelic.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Adelic logarithms for the local order calculation in Theorem 2 -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith

/-- For the contact calculation in Theorem 2, the log norm of an integer at every embedding
above a rational prime reads its ordinary prime exponent, without any local field degree factor. -/
public theorem log_abv_intCast (z : ℤ) (hz : z ≠ 0)
    (p : Nat.Primes) (v : Emb qbar) (hv : v.base = some p) :
    Real.log (v.abv (z : qbar)) = -(z.natAbs.factorization p.val : ℝ) * Real.log p.val := by
  let : Fact p.val.Prime := primes_fact p
  obtain ⟨base, f⟩ := v
  change base = some p at hv
  subst base
  rw [← Emb.norm_hom, map_intCast]
  change Real.log ‖(z : PadicAlgCl p.val)‖ = _
  have hnorm : ‖(z : PadicAlgCl p.val)‖ = ‖(z : ℚ_[p.val])‖ := by
    simpa only [PadicAlgCl.coe_eq, map_intCast] using
      PadicAlgCl.norm_extends p.val (z : ℚ_[p.val])
  rw [hnorm, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hz),
    Real.log_zpow, Padic.valuation_intCast, padicValInt,
    Nat.factorization_def _ p.property, Int.cast_neg, Int.cast_natCast]

end AbcDConjecture.Extended
