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
public import AbcDConjecture.Green.Projective
public import AbcDConjecture.Green.ProjectiveChart
public import Mathlib.LinearAlgebra.Dimension.Finrank
import AbcDConjecture.Green.CurveBlocks
import AbcDConjecture.Green.Field.Basic
import AbcDConjecture.Green.Independent
import AbcDConjecture.Green.Partition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Order.Filter.Germ.Basic

/-! # Green's theorem for entire curves on a Fermat hypersurface

The coordinate assumption is local holomorphicity of the projective map, not the existence
of a global homogeneous lift. At degree `d ≥ N²`, the meromorphic affine coordinates split
into proportionality blocks whose power sums vanish independently.
-/

public section

open Filter MeromorphicOn.GermRing
open scoped BigOperators

namespace AbcDConjecture.Green

/-- Green's entire-curve theorem, cited in Remark 8.2. Inactive coordinates vanish
identically. Each active block has at least two members and independently satisfies the
Fermat equation. The image lies in the indicated linear subspace, which lies on the Fermat
cone and has projective dimension at most `⌊(N - 1) / 2⌋`. -/
theorem entire_curve_on_fermat {N d : ℕ} (hN : 1 ≤ N) (hd : N ^ 2 ≤ d)
    {f : ℂ → Projectivization ℂ (Fin (N + 1) → ℂ)} (hf : IsHolomorphicCurve f)
    (hF : ∀ z, ∑ i, (f z).rep i ^ d = 0) :
    ∃ (reps : Finset (Fin (N + 1))) (g : Fin (N + 1) → Option reps) (c : Fin (N + 1) → ℂ),
      (∀ i, g i = none ↔ ∀ z, (f z).rep i = 0) ∧
      (∀ i (j : reps), g i = some j → c i ≠ 0) ∧
      (∀ j : reps, 2 ≤ (blockFiber g (some j)).card) ∧
      (∀ j : reps, ∑ i ∈ blockFiber g (some j), c i ^ d = 0) ∧
      (∀ z, (f z).rep ∈ blockSubspace g c) ∧
      (∀ x ∈ blockSubspace g c, ∑ i, x i ^ d = 0) ∧
      Module.finrank ℂ (blockSubspace g c) ≤ (N + 1) / 2 := by
  obtain ⟨b, hb⟩ := exists_rep_apply_ne_zero f 0
  let u (i : Fin (N + 1)) : Mero := toGerm (hf.meromorphic_ratio b i)
  have hsum : (∑ i, u i ^ d) = 0 := by
    apply Subtype.ext
    let φ : (ℂ → ℂ) →+* Germ (codiscrete ℂ) ℂ := Germ.coeRingHom _
    have heq : ∑ i, (ratio f b i) ^ d = 0 := funext fun z ↦ by
      simpa only [Finset.sum_apply, Pi.pow_apply, Pi.zero_apply] using
        sum_pow_ratio_eq_zero (b := b) d (hF z)
    have he := congrArg φ heq
    let ψ := (MeromorphicOn.germRing ℂ Set.univ).subtype
    change ψ (∑ i, u i ^ d) = ψ 0
    simp only [map_sum, map_pow, map_zero] at he ⊢
    exact he
  obtain ⟨P⟩ := exists_proportionalPartition ℂ (fun i ↦ u i ^ d)
    (powerSubfamily_linearIndependent hN hd u) hsum
  simpa only [Fintype.card_fin] using projective_blocks_of_partition hf ⟨0, hb⟩
    ((Nat.pow_pos hN).trans_le hd) P

end AbcDConjecture.Green
