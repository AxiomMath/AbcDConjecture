/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.Global
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Tactic.Linarith.Frontend

/-! # Uniform height from a strict width gap -/

namespace AbcDConjecture.Sparse

open UniqueFactorizationMonoid (radical)

/-- The global primitive radical estimate and the corner-product inequality bound the height. -/
public theorem normalized_height_bound (α : Type*) [Fintype α]
    (hm : 3 ≤ Fintype.card α) (c k W : ℕ) (hw : k * (Fintype.card α - 1).choose 2 < W) :
    ∃ B : ℕ, ∀ b : α → ℤ, IsPrimitiveRelation Finset.univ b → NoVanishingSubsum Finset.univ b →
      radical (∏ e, (b e).natAbs) ^ W ≤ c ^ W * (Finset.univ.sup fun e ↦ (b e).natAbs) ^ k →
      (Finset.univ.sup fun e ↦ (b e).natAbs) ≤ B := by
  let n := Fintype.card α - 1
  have hn : 2 ≤ n := by omega
  let e : Fin (n + 1) ≃ α := (Fintype.equivFinOfCardEq (by omega)).symm
  have he : Finset.univ.map e.toEmbedding = Finset.univ := Finset.map_univ_equiv e
  let ε : ℝ := 1 / ((k : ℝ) + 2)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨div_pos zero_lt_one hden, (div_lt_iff₀ hden).2 (by linarith)⟩
  have hkε : (k : ℝ) * ε < 1 := by
    dsimp only [ε]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hden).2 (by linarith)
  let t : ℝ := (n.choose 2 : ℝ) + ε
  have ht : 0 ≤ t := add_nonneg (Nat.cast_nonneg _) hε.1.le
  have hw' : (k : ℝ) * (n.choose 2 : ℝ) + 1 ≤ (W : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hw)
  have hgap : 0 < (W : ℝ) - (k : ℝ) * t := by
    dsimp only [t]
    rw [mul_add]
    linarith
  obtain ⟨C, hC⟩ := global_integer_radical_bound n hn ε hε
  let C' : ℝ := max 1 C
  let c' : ℝ := max 1 (c : ℝ)
  have hC' : 0 ≤ C' := zero_le_one.trans (le_max_left _ _)
  have hc' : 0 ≤ c' := zero_le_one.trans (le_max_left _ _)
  let D : ℝ := C' ^ (W : ℝ) * c' ^ ((W : ℝ) * t)
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg hC' _) (Real.rpow_nonneg hc' _)
  obtain ⟨B, hB⟩ := exists_nat_ge (D ^ ((W : ℝ) - (k : ℝ) * t)⁻¹)
  refine ⟨B, fun b hb hsub hcorner ↦ ?_⟩
  let x : Fin (n + 1) → ℤ := b ∘ e
  have hx : IsPrimitiveRelation Finset.univ x := by
    refine ⟨fun i _ ↦ hb.1 (e i) (Finset.mem_univ _), ?_, ?_⟩
    · have hsum := Finset.sum_map Finset.univ e.toEmbedding b
      rw [he] at hsum
      exact hsum.symm.trans hb.2.1
    · rw [Finset.gcd_def, show x = b ∘ e from rfl, ← Multiset.map_map,
        Multiset.map_univ_val_equiv, ← Finset.gcd_def]
      exact hb.2.2
  have hxsub : NoVanishingSubsum Finset.univ x := by
    intro I hI hproper
    have hproper' : I.map e.toEmbedding ⊂ Finset.univ := by
      rw [← he]
      exact Finset.map_ssubset_map.mpr hproper
    simpa only [Finset.sum_map, x, Function.comp_apply, Equiv.coe_toEmbedding] using
      hsub (I.map e.toEmbedding) hI.map hproper'
  have hsup : (Finset.univ.sup fun i ↦ (x i).natAbs) =
      (Finset.univ.sup fun i ↦ (b i).natAbs) := by
    simpa only [he, x, Function.comp_def, Equiv.coe_toEmbedding] using
      (Finset.sup_map Finset.univ e.toEmbedding (fun i ↦ (b i).natAbs)).symm
  have hprod : (∏ i, (x i).natAbs) = ∏ i, (b i).natAbs := by
    simpa only [he, x, Function.comp_apply, Equiv.coe_toEmbedding] using
      (Finset.prod_map Finset.univ e.toEmbedding (fun i ↦ (b i).natAbs)).symm
  let H : ℝ := (Finset.univ.sup fun i ↦ (b i).natAbs : ℕ)
  let R : ℝ := (radical (∏ i, (b i).natAbs) : ℕ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  let i₀ := e ⟨0, by omega⟩
  have hH : 0 < H := Nat.cast_pos.mpr <|
    (Int.natAbs_pos.mpr (hb.1 i₀ (Finset.mem_univ _))).trans_le
      (Finset.le_sup (f := fun i ↦ (b i).natAbs) (Finset.mem_univ i₀))
  have hbound := hC x hx hxsub
  rw [hsup, hprod] at hbound
  have hheight : H ≤ C' * R ^ t :=
    hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR _))
  have hcorner' : R ^ W ≤ (c : ℝ) ^ W * H ^ k := by
    dsimp only [H, R]
    exact_mod_cast hcorner
  have hcornerReal : R ^ (W : ℝ) ≤ c' ^ (W : ℝ) * H ^ (k : ℝ) := by
    simp only [Real.rpow_natCast]
    exact hcorner'.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) W) (pow_nonneg hH.le _))
  have hpower : H ^ (W : ℝ) ≤ D * H ^ ((k : ℝ) * t) := calc
    H ^ (W : ℝ) ≤ (C' * R ^ t) ^ (W : ℝ) := Real.rpow_le_rpow hH.le hheight (Nat.cast_nonneg _)
    _ = C' ^ (W : ℝ) * (R ^ (W : ℝ)) ^ t := by
      rw [Real.mul_rpow hC' (Real.rpow_nonneg hR _), ← Real.rpow_mul hR,
        mul_comm t (W : ℝ), Real.rpow_mul hR]
    _ ≤ C' ^ (W : ℝ) * (c' ^ (W : ℝ) * H ^ (k : ℝ)) ^ t :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hR _) hcornerReal ht)
        (Real.rpow_nonneg hC' _)
    _ = D * H ^ ((k : ℝ) * t) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hc' _) (Real.rpow_nonneg hH.le _),
        ← Real.rpow_mul hc', ← Real.rpow_mul hH.le, ← mul_assoc]
  have hcancel : H ^ ((W : ℝ) - (k : ℝ) * t) ≤ D := by
    rw [Real.rpow_sub hH]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hH _)).2 hpower
  have hfinal : H ≤ (B : ℝ) :=
    ((Real.le_rpow_inv_iff_of_pos hH.le hD hgap).2 hcancel).trans hB
  exact Nat.cast_le.mp hfinal

end AbcDConjecture.Sparse
