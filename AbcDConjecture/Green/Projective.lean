/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.ProjectiveChart
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin

/-! # Holomorphic projective curves and their coordinate ratios

A curve is holomorphic if it has analytic coordinates in a suitable affine chart near each
point. Raw coordinate ratios are defined on all of `ℂ` by totalized division; the arbitrary
choice of projective representative never has to be analytic or continuous.
-/

public section

open Filter
open scoped BigOperators Topology

namespace AbcDConjecture.Green

variable {ι : Type*} {f : ℂ → Projectivization ℂ (ι → ℂ)} {b c i : ι} {p : ℂ}

/-- At each point at least one homogeneous coordinate is nonzero. -/
theorem exists_rep_apply_ne_zero (f : ℂ → Projectivization ℂ (ι → ℂ)) (p : ℂ) :
    ∃ b : ι, (f p).rep b ≠ 0 := by
  by_contra! h
  exact (f p).rep_nonzero (funext h)

/-- Raw ratios can be computed in any chart whose denominator is nonzero, even when the
raw ratio's own denominator vanishes. -/
theorem ratio_eq_div_ratio (hc : (f p).rep c ≠ 0) :
    ratio f b i p = ratio f c i p / ratio f c b p :=
  (div_div_div_cancel_right₀ hc _ _).symm

/-- Every raw coordinate ratio of a holomorphic projective curve is meromorphic. -/
theorem IsHolomorphicCurve.meromorphic_ratio (hf : IsHolomorphicCurve f) (b i : ι) :
    Meromorphic (ratio f b i) := by
  intro p
  obtain ⟨c, hc, ha⟩ := hf p
  refine ((ha i).meromorphicAt.fun_div (ha b).meromorphicAt).congr ?_
  exact (eventually_nhdsWithin_of_eventually_nhds hc).mono
    fun z hz => (ratio_eq_div_ratio (f := f) (b := b) (i := i) hz).symm

private theorem rep_apply_eventually_zero_or_eventually_ne_zero (hf : IsHolomorphicCurve f)
    (b : ι) (p : ℂ) :
    (∀ᶠ z in 𝓝 p, (f z).rep b = 0) ∨ (∀ᶠ z in 𝓝[≠] p, (f z).rep b ≠ 0) := by
  obtain ⟨c, hc, ha⟩ := hf p
  rcases (ha b).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · left
    filter_upwards [hc, hzero] with z hcz hbz
    simpa [ratio, hcz] using hbz
  · right
    exact hne.mono fun z hz h => hz (by simp [ratio, h])

/-- A homogeneous coordinate that is nonzero somewhere is nonzero off a discrete set.
The set where it vanishes on a neighborhood is both open and closed by isolated zeros
in the local charts, and hence is empty. -/
theorem IsHolomorphicCurve.eventually_rep_ne_zero (hf : IsHolomorphicCurve f)
    (hb : ∃ z, (f z).rep b ≠ 0) : ∀ᶠ z in codiscrete ℂ, (f z).rep b ≠ 0 := by
  let S : Set ℂ := {p | ∀ᶠ z in 𝓝 p, (f z).rep b = 0}
  have hSopen : IsOpen S := isOpen_setOfPred_eventually_nhds
  have zero_of_mem {z : ℂ} (hz : z ∈ S) : (f z).rep b = 0 :=
    (show ∀ᶠ w in 𝓝 z, (f w).rep b = 0 from hz).self_of_nhds
  have hSclosed : IsClosed S := by
    refine isClosed_iff_frequently.mpr fun p hp => ?_
    by_contra hnot
    have hfreq : ∃ᶠ z in 𝓝[≠] p, z ∈ S := frequently_nhdsWithin_iff.mpr
      (hp.mono fun z hz => ⟨hz, by rintro (rfl : z = p); exact hnot hz⟩)
    rcases rep_apply_eventually_zero_or_eventually_ne_zero hf b p with hzero | hne
    · exact hnot hzero
    · exact hfreq (hne.mono fun z hz hzS => hz (zero_of_mem hzS))
  have hSempty : S = ∅ := by
    rcases isClopen_iff.mp (show IsClopen S from ⟨hSclosed, hSopen⟩) with hempty | huniv
    · exact hempty
    · obtain ⟨z, hz⟩ := hb
      have hzS : z ∈ S := huniv ▸ Set.mem_univ z
      exact (hz (zero_of_mem hzS)).elim
  refine eventually_codiscrete_iff_forall_eventually_nhdsNE.mpr fun p => ?_
  rcases rep_apply_eventually_zero_or_eventually_ne_zero hf b p with hzero | hne
  · have hp : p ∈ S := hzero
    simp [hSempty] at hp
  · exact hne

/-- Away from a zero denominator the raw ratio tuple and the representative belong to
exactly the same linear subspaces. -/
theorem ratio_mem_iff (L : Submodule ℂ (ι → ℂ)) (hb : (f p).rep b ≠ 0) :
    (fun i => ratio f b i p) ∈ L ↔ (f p).rep ∈ L := by
  have heq : (fun i => ratio f b i p) = ((f p).rep b)⁻¹ • (f p).rep := by
    funext i
    change (f p).rep i / (f p).rep b = ((f p).rep b)⁻¹ * (f p).rep i
    rw [div_eq_mul_inv, mul_comm]
  rw [heq, L.smul_mem_iff (inv_ne_zero hb)]

/-- Codiscrete membership of a normalized tuple in a closed linear subspace implies
membership of all representatives, including over zeros of the normalizing coordinate. -/
theorem IsHolomorphicCurve.rep_mem_of_eventually_ratio_mem_of_closed (hf : IsHolomorphicCurve f)
    {L : Submodule ℂ (ι → ℂ)} (hL : IsClosed (L : Set (ι → ℂ)))
    (hb : ∃ z, (f z).rep b ≠ 0) (h : ∀ᶠ z in codiscrete ℂ, (fun i => ratio f b i z) ∈ L)
    (p : ℂ) : (f p).rep ∈ L := by
  obtain ⟨c, hc, ha⟩ := hf p
  have hlift : ContinuousAt (fun z i => ratio f c i z) p :=
    continuousAt_pi.mpr fun i => (ha i).continuousAt
  have hmem : ∀ᶠ z in 𝓝[≠] p, (fun i => ratio f c i z) ∈ L := by
    filter_upwards [(h.and (hf.eventually_rep_ne_zero hb)).filter_mono (nhdsNE_le_codiscrete p),
      eventually_nhdsWithin_of_eventually_nhds hc] with z hz hcz
    exact (ratio_mem_iff L hcz).mpr ((ratio_mem_iff L hz.2).mp hz.1)
  exact (ratio_mem_iff L (mem_of_mem_nhds hc)).mp
    (hL.mem_of_tendsto (hlift.mono_left nhdsWithin_le_nhds) hmem)

/-- For finitely many coordinates, every linear subspace is closed, so codiscrete
membership of a normalized tuple gives pointwise projective containment. -/
theorem IsHolomorphicCurve.rep_mem_of_eventually_ratio_mem [Finite ι] (hf : IsHolomorphicCurve f)
    {L : Submodule ℂ (ι → ℂ)} (hb : ∃ z, (f z).rep b ≠ 0)
    (h : ∀ᶠ z in codiscrete ℂ, (fun i => ratio f b i z) ∈ L) (p : ℂ) : (f p).rep ∈ L :=
  hf.rep_mem_of_eventually_ratio_mem_of_closed L.closed_of_finiteDimensional hb h p

/-- Passing to raw ratios preserves the homogeneous signed Fermat identity, pointwise
with totalized division. -/
theorem sum_mul_pow_ratio_eq_zero [Fintype ι] (a : ι → ℂ) (d : ℕ)
    (h : ∑ i, a i * (f p).rep i ^ d = 0) : ∑ i, a i * ratio f b i p ^ d = 0 := by
  simp only [ratio, div_pow, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]

/-- Passing to raw ratios preserves the ordinary Fermat identity. -/
theorem sum_pow_ratio_eq_zero [Fintype ι] (d : ℕ)
    (h : ∑ i, (f p).rep i ^ d = 0) : ∑ i, ratio f b i p ^ d = 0 := by
  simpa only [one_mul] using
    (sum_mul_pow_ratio_eq_zero (b := b) (fun _ => (1 : ℂ)) d (by simpa only [one_mul]))

end AbcDConjecture.Green
