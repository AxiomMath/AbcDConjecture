/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Operations
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.Order.Interval.Finset.Defs

/-! # Finiteness of primitive integral representatives -/

namespace AbcDConjecture.Arithmetic

/-- Finitely many rational directions have only finitely many primitive integer representatives. -/
public theorem finite_primitive_projective_lifts
    {ι : Type*} [Fintype ι] [Nonempty ι] (S : Set (Projectivization ℚ (ι → ℚ)))
    (hS : S.Finite) : {x : ι → ℤ | Finset.univ.gcd (fun i ↦ (x i).natAbs) = 1 ∧
      ∃ hx, Projectivization.mk ℚ (fun i ↦ (x i : ℚ)) hx ∈ S}.Finite := by
  obtain ⟨B, hB⟩ := (hS.image (Projectivization.mulHeight (K := ℚ) (ι := ι))).bddAbove
  refine (Set.Finite.pi' (t := fun _ : ι ↦ Set.Icc (-⌈B⌉) ⌈B⌉)
    (fun _ ↦ Set.finite_Icc _ _)).subset ?_
  rintro x ⟨hgcd, hx, hxS⟩ i
  have hgcd' : Finset.univ.gcd x = 1 := by
    have hcast : ((Finset.univ.gcd x).natAbs : ℤ) = Finset.univ.gcd x :=
      (Int.natCast_natAbs _).trans (abs_of_nonneg Finset.Int.finsetGcd_nonneg)
    have hd : (Finset.univ.gcd x).natAbs ∣ 1 := by
      rw [← hgcd]
      apply Finset.dvd_gcd
      intro j hj
      apply Int.natCast_dvd.mp
      rw [hcast]
      exact Finset.gcd_dvd hj
    rw [← hcast, Nat.dvd_one.mp hd, Nat.cast_one]
  have hheight : ((⨆ j, |x j| : ℤ) : ℝ) ≤ B := by
    have h := hB (Set.mem_image_of_mem Projectivization.mulHeight hxS)
    rw [Projectivization.mulHeight_mk] at h
    exact (Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd').ge.trans h
  have hi : (|x i| : ℤ) ≤ ⌈B⌉ := Int.cast_le.mp <|
    (Int.cast_le.mpr (Finite.le_ciSup (fun j ↦ |x j|) i)).trans (hheight.trans (Int.le_ceil B))
  exact abs_le.mp hi

end AbcDConjecture.Arithmetic
