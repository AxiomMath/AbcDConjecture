/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Green.Blocks
public import AbcDConjecture.Green.Field.Basic
public import AbcDConjecture.Green.Partition
public import AbcDConjecture.Green.Projective
public import AbcDConjecture.Green.ProjectiveChart
import AbcDConjecture.Green.RootBlocks
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic

/-! # Projective containment from a meromorphic block partition -/

public section

open Filter
open scoped BigOperators
open MeromorphicOn.GermRing

namespace AbcDConjecture.Green

/-- Lift a cancelling partition of the meromorphic coordinate powers to a block subspace
containing the entire projective image, including points outside the normalization chart. -/
theorem projective_blocks_of_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℂ → Projectivization ℂ (ι → ℂ)} (hf : IsHolomorphicCurve f) {b : ι}
    (hb : ∃ z, (f z).rep b ≠ 0) {d : ℕ} (hd : 0 < d)
    (P : ProportionalPartition ℂ (fun i => (toGerm (hf.meromorphic_ratio b i)) ^ d)) :
    ∃ (reps : Finset ι) (g : ι → Option reps) (c : ι → ℂ),
      (∀ i, g i = none ↔ ∀ z, (f z).rep i = 0) ∧
      (∀ i (j : reps), g i = some j → c i ≠ 0) ∧
      (∀ j : reps, 2 ≤ (blockFiber g (some j)).card) ∧
      (∀ j : reps, (∑ i ∈ blockFiber g (some j), c i ^ d) = 0) ∧
      (∀ z, (f z).rep ∈ blockSubspace g c) ∧
      (∀ x ∈ blockSubspace g c, (∑ i, x i ^ d) = 0) ∧
      Module.finrank ℂ (blockSubspace g c) ≤ Fintype.card ι / 2 := by
  let u (i : ι) : Mero := toGerm (hf.meromorphic_ratio b i)
  change ProportionalPartition ℂ (fun i => u i ^ d) at P
  obtain ⟨c, hnone, hsome, hsum⟩ := P.exists_rootCoeffs hd
  have hu (i : ι) : ratio f b i =ᶠ[codiscrete ℂ] out (u i) :=
    out_eventuallyEq (coe_toGerm (hf.meromorphic_ratio b i)).symm
  -- Realize all of the meromorphic identities simultaneously on the codiscrete filter.
  have hrelations : ∀ᶠ z in codiscrete ℂ, ∀ i,
      match P.group i with
      | none => ratio f b i z = 0
      | some j => ratio f b i z = c i * ratio f b j z := by
    refine eventually_all.mpr fun i => ?_
    cases hi : P.group i with
    | none =>
      have hz : out (u i) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
        rw [(hnone i hi).1]
        exact out_zero
      exact (hu i).trans hz
    | some j =>
      have heq : u i = algebraMap ℂ Mero (c i) * u j := by
        rw [← Algebra.smul_def]
        exact (hsome i j hi).2.1
      filter_upwards [hu i, hu j, out_mul (algebraMap ℂ Mero (c i)) (u j),
        out_algebraMap (U := Set.univ) (c i)] with z hiz hjz hpz hcz
      rw [hiz, heq, hpz]
      change out (algebraMap ℂ Mero (c i)) z * out (u j) z = _
      rw [hcz, ← hjz]
  have hratio_mem : ∀ᶠ z in codiscrete ℂ, (fun i => ratio f b i z) ∈ blockSubspace P.group c :=
    hrelations.mono fun z hz => mem_blockSubspace_iff.mpr ⟨fun j => ratio f b j z,
      fun i hi => by simpa only [hi] using hz i,
      fun i j hi => by simpa only [hi] using hz i⟩
  have hmem (z : ℂ) : (f z).rep ∈ blockSubspace P.group c :=
    hf.rep_mem_of_eventually_ratio_mem hb hratio_mem z
  have hsize (j : P.reps) : 2 ≤ (blockFiber P.group (some j)).card := by
    simpa only [blockFiber_some_eq_blockIndices] using (P.one_lt_card j).nat_succ_le
  refine ⟨P.reps, P.group, c, ?_, fun i j hi => (hsome i j hi).1, hsize, hsum, hmem,
    fun x hx => sum_pow_eq_zero_of_mem_blockSubspace hd hsum hx,
    finrank_blockSubspace_le P.group c hsize⟩
  intro i
  constructor
  · intro hi z
    exact (mem_blockSubspace_iff.mp (hmem z)).choose_spec.1 i hi
  · intro hz
    have hui : u i = 0 := by
      apply Subtype.ext
      change (ratio f b i : Germ (codiscrete ℂ) ℂ) = ((0 : ℂ → ℂ) : Germ (codiscrete ℂ) ℂ)
      let L := Submodule.pi ({i} : Set ι) (fun _ => (⊥ : Submodule ℂ ℂ))
      have hL (x : ι → ℂ) : x ∈ L ↔ x i = 0 := by simp [L, Submodule.mem_pi]
      exact Germ.coe_eq.mpr ((hf.eventually_rep_ne_zero hb).mono fun z hbz =>
        (hL _).mp ((ratio_mem_iff L hbz).mpr ((hL _).mpr (hz z))))
    cases hi : P.group i with
    | none => rfl
    | some j =>
      have huj : u j ≠ 0 := fun hz' => P.independent.ne_zero j (by simp [hz', hd.ne'])
      obtain ⟨hc, hrel, _⟩ := hsome i j hi
      exact (smul_ne_zero hc huj (hrel.symm.trans hui)).elim

end AbcDConjecture.Green
