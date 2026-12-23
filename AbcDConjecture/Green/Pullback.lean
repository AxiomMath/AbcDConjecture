/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Field.Basic
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import AbcDConjecture.Green.Periodic
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Exponential pullback of a meromorphic circuit

Reparametrization preserves linear independence. An independent family of size at least two
has a nonconstant member, whose pullback has characteristic larger than every multiple of
`log r` for all sufficiently large radii.
-/

@[expose] public section

open Filter Function MeromorphicOn.GermRing Set ValueDistribution

namespace AbcDConjecture.Green

theorem pullback_congr {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    (h : f =ᶠ[codiscrete ℂ] g) :
    toGerm (meromorphic_comp_exp hf) = toGerm (meromorphic_comp_exp hg) :=
  Subtype.ext (Germ.coe_eq.mpr ((eventuallyEq_comp_exp_codiscrete_iff hf hg).mpr h))

/-- Reparametrization of meromorphic functions by the complex exponential, as a field
homomorphism fixing complex constants. -/
noncomputable def expPullback : Mero →ₐ[ℂ] Mero where
  toFun a := toGerm (meromorphic_comp_exp (meromorphic_out a))
  map_one' := pullback_congr (meromorphic_out 1) (meromorphicOn_univ.1 (MeromorphicOn.const 1))
    out_one
  map_mul' a b := pullback_congr (meromorphic_out (a * b))
    ((meromorphic_out a).mul (meromorphic_out b)) (out_mul a b)
  map_zero' := pullback_congr (meromorphic_out 0) (meromorphicOn_univ.1 (MeromorphicOn.const 0))
    out_zero
  map_add' a b := pullback_congr (meromorphic_out (a + b))
    ((meromorphic_out a).add (meromorphic_out b)) (out_add a b)
  commutes' c := pullback_congr (meromorphic_out (algebraMap ℂ Mero c))
    (meromorphicOn_univ.1 (MeromorphicOn.const c)) (out_algebraMap c)

/-- A linearly independent family in a field extension of cardinality greater than one has
an entry outside the scalar field. -/
theorem exists_notMem_range_algebraMap_of_linearIndependent {k K ι : Type*} [Field k] [Field K]
    [Algebra k K] [Fintype ι] {y : ι → K} (hy : LinearIndependent k y)
    (hcard : 1 < Fintype.card ι) : ∃ i, y i ∉ Set.range (algebraMap k K) := by
  by_contra! h
  choose c hc using h
  have hind : LinearIndependent k c := by
    apply LinearIndependent.of_comp (Algebra.linearMap k K)
    simpa only [comp_def, Algebra.linearMap_apply, hc] using hy
  have hle := hind.fintype_card_le_finrank
  simp only [Module.finrank_self] at hle
  exact (not_lt_of_ge hle) hcard

/-- The pulled-back characteristic of a nonscalar meromorphic function has superlogarithmic
growth. This is stated for the chosen representative, so there is no need to assume that
representatives themselves are periodic. -/
theorem eventually_mul_log_le_characteristic_out_expPullback {a : Mero}
    (ha : a ∉ Set.range (algebraMap ℂ Mero)) (C : ℝ) :
    ∀ᶠ r in atTop, C * Real.log r ≤ characteristic (out (expPullback a)) ⊤ r := by
  have hnc (c : ℂ) : ¬ out a =ᶠ[codiscrete ℂ] fun _ ↦ c := by
    intro h
    apply ha
    refine ⟨c, Subtype.ext ?_⟩
    rw [← coe_out a]
    exact Germ.coe_eq.mpr h.symm
  have heq : out a ∘ Complex.exp =ᶠ[codiscrete ℂ] out (expPullback a) :=
    out_eventuallyEq rfl
  filter_upwards [eventually_mul_log_le_characteristic_comp_exp (meromorphic_out a) hnc C,
    eventually_gt_atTop (0 : ℝ)] with r hr hr₀
  rwa [← characteristic_congr_codiscrete heq hr₀.ne']

end AbcDConjecture.Green
