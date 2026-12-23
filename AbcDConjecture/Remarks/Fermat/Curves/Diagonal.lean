/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import AbcDConjecture.Remarks.Fermat.Curves.DiagonalScheme
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Adjoin.Field

/-! # Diagonal lines from two cancelling pairs -/

open MvPolynomial

namespace AbcDConjecture.Remarks.Fermat

open Plane

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {n : ℕ} {a : Fin 4 → Kˣ}

private theorem pair_root_cancel (b e : Kˣ) {c : K}
    (hc : (b : K) * c ^ n + (e : K) = 0) {x y : F} (hxy : x = algebraMap K F c * y) :
    algebraMap K F (b : K) * x ^ n + algebraMap K F (e : K) * y ^ n = 0 := by
  rw [hxy, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, ← add_mul, ← map_add, hc, map_zero,
    zero_mul]

private theorem exists_ratio_of_pair_cancel [IsAlgClosed K] (hn : 0 < n) (b e : Kˣ) {x y : F}
    (h : algebraMap K F (b : K) * x ^ n + algebraMap K F (e : K) * y ^ n = 0) :
    ∃ c : K, (b : K) * c ^ n + (e : K) = 0 ∧ x = algebraMap K F c * y := by
  have hb : algebraMap K F (b : K) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero b)
  by_cases hy : y = 0
  · have hx : x = 0 := by
      rw [hy, zero_pow hn.ne', mul_zero, add_zero] at h
      exact (pow_eq_zero_iff hn.ne').mp ((mul_eq_zero.mp h).resolve_left hb)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(e : K) / (b : K)) hn
    refine ⟨c, ?_, by rw [hx, hy, mul_zero]⟩
    rw [hc, mul_comm (b : K), div_mul_cancel₀ _ (Units.ne_zero b), neg_add_cancel]
  · have hp : (x / y) ^ n = algebraMap K F (-(e : K) / (b : K)) := by
      rw [div_pow, map_div₀, map_neg, div_eq_div_iff (pow_ne_zero _ hy) hb, neg_mul,
        mul_comm (x ^ n)]
      exact eq_neg_iff_add_eq_zero.mpr h
    have hInt : IsIntegral K (x / y) := by
      apply IsIntegral.of_pow hn
      rw [hp]
      exact isIntegral_algebraMap
    obtain ⟨c, hc⟩ := hInt.mem_range_algebraMap_of_minpoly_splits (K := K) (IsAlgClosed.splits _)
    have hpow : c ^ n = -(e : K) / (b : K) := (algebraMap K F).injective (by rw [map_pow, hc, hp])
    refine ⟨c, ?_, (eq_div_iff hy).mp hc |>.symm⟩
    rw [hpow, mul_comm (b : K), div_mul_cancel₀ _ (Units.ne_zero b), neg_add_cancel]

private theorem equation_eval (v : Fin 4 → F) (r s : Fin 4) (c : K) :
    aeval v (diagonalEquation r s c) = 0 ↔ v r = algebraMap K F c * v s := by
  simp [diagonalEquation, sub_eq_zero]

/-- Two paired cancellations over an extension field determine a diagonal line over the
algebraically closed base, including when both coordinates in one pair vanish. -/
public theorem exists_diagonalData_of_paired_cancel [IsAlgClosed K] (hn : 0 < n)
    (v : Fin 4 → F) (p : Equiv.Perm (Fin 4))
    (h₁ : algebraMap K F (a (p 0) : K) * v (p 0) ^ n +
      algebraMap K F (a (p 1) : K) * v (p 1) ^ n = 0)
    (h₂ : algebraMap K F (a (p 2) : K) * v (p 2) ^ n +
      algebraMap K F (a (p 3) : K) * v (p 3) ^ n = 0) :
    ∃ D : DiagonalData n a, D.p = p ∧
      aeval v (diagonalEquation (D.p 0) (D.p 1) D.c) = 0 ∧
      aeval v (diagonalEquation (D.p 2) (D.p 3) D.d) = 0 := by
  obtain ⟨c, hc, hvc⟩ := exists_ratio_of_pair_cancel hn _ _ h₁
  obtain ⟨d, hd, hvd⟩ := exists_ratio_of_pair_cancel hn _ _ h₂
  exact ⟨⟨p, c, d, hc, hd⟩, rfl, (equation_eval ..).mpr hvc, (equation_eval ..).mpr hvd⟩

/-- An image specified by homogeneous coordinate evaluations lies on a given diagonal line
exactly when its tuple satisfies both of the line's equations. Take `Z` to be the image of a
field-valued point, or that of an integral closed subvariety evaluated at its generic point. -/
public theorem subset_diagonalLine_iff (Z : Set (signedSurface n a)) (v : Fin 4 → F)
    (heval : ∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
      (Z ⊆ surfaceZeroLocus n a f ↔ aeval v f = 0))
    (D : DiagonalData n a) :
    Z ⊆ Set.range (diagonalLine D) ↔
      aeval v (diagonalEquation (D.p 0) (D.p 1) D.c) = 0 ∧
      aeval v (diagonalEquation (D.p 2) (D.p 3) D.d) = 0 := by
  rw [← heval _ 1 (diagonalEquation_homogeneous _ _ _),
    ← heval _ 1 (diagonalEquation_homogeneous _ _ _)]
  exact ⟨fun h ↦ ⟨fun x hx ↦ ((mem_range_diagonalLine D x).mp (h hx)).1,
    fun x hx ↦ ((mem_range_diagonalLine D x).mp (h hx)).2⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ (mem_range_diagonalLine D x).mpr ⟨h₁ hx, h₂ hx⟩⟩

/-- Paired cancellations of the homogeneous coordinates are equivalent to containment
in a geometric diagonal line with the same pairing. -/
public theorem exists_diagonalLine_iff_paired_cancel [IsAlgClosed K] (hn : 0 < n)
    (Z : Set (signedSurface n a)) (v : Fin 4 → F)
    (heval : ∀ (f : MvPolynomial (Fin 4) K) (b : ℕ), f.IsHomogeneous b →
      (Z ⊆ surfaceZeroLocus n a f ↔ aeval v f = 0))
    (p : Equiv.Perm (Fin 4)) :
    (∃ D : DiagonalData n a, D.p = p ∧ Z ⊆ Set.range (diagonalLine D)) ↔
      (algebraMap K F (a (p 0) : K) * v (p 0) ^ n +
        algebraMap K F (a (p 1) : K) * v (p 1) ^ n = 0) ∧
      (algebraMap K F (a (p 2) : K) * v (p 2) ^ n +
        algebraMap K F (a (p 3) : K) * v (p 3) ^ n = 0) := by
  constructor
  · rintro ⟨D, rfl, h⟩
    obtain ⟨h₁, h₂⟩ := (subset_diagonalLine_iff Z v heval D).mp h
    exact ⟨pair_root_cancel _ _ D.hc ((equation_eval ..).mp h₁),
      pair_root_cancel _ _ D.hd ((equation_eval ..).mp h₂)⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨D, hp, hc, hd⟩ := exists_diagonalData_of_paired_cancel hn v p h₁ h₂
    exact ⟨D, hp, (subset_diagonalLine_iff Z v heval D).mpr ⟨hc, hd⟩⟩

end AbcDConjecture.Remarks.Fermat
