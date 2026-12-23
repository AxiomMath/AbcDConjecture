/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Change of chart for the adjunction frame

Writing the signed affine volume by a determinant with the homogeneous coordinate vector as
its first row incorporates all chart signs. The extra terms from differentiating the denominator
are multiples of that first row and do not change the determinant.
-/

public section

open Matrix
open scoped Matrix

namespace AbcDConjecture.Plane.Adjunction

variable {R : Type*} [CommRing R]

/--
The homogeneous volume evaluated on the radial vector, normal vector and two tangent vectors.
-/
noncomputable def volume (x s v w : Fin 4 → R) : R := Matrix.detRowAlternating ![x, s, v, w]

/-- The homogeneous volume is the determinant with the four vectors as its rows. -/
theorem volume_eq_det (x s v w : Fin 4 → R) :
    volume x s v w = (Matrix.of ![x, s, v, w]).det := by
  unfold volume
  rfl

omit [CommRing R] in
private theorem update_one (x s v w y : Fin 4 → R) :
    Function.update ![x, s, v, w] 1 y = ![x, y, v, w] := by
  ext j
  fin_cases j <;> rfl

omit [CommRing R] in
private theorem update_two (x s v w y : Fin 4 → R) :
    Function.update ![x, s, v, w] 2 y = ![x, s, y, w] := by
  ext j
  fin_cases j <;> rfl

omit [CommRing R] in
private theorem update_three (x s v w y : Fin 4 → R) :
    Function.update ![x, s, v, w] 3 y = ![x, s, v, y] := by
  ext j
  fin_cases j <;> rfl

private theorem volume_add_third (x s v w : Fin 4 → R) (c : R) :
    volume x s (v + c • x) w = volume x s v w := by
  unfold volume
  have h : Matrix.detRowAlternating ![x, s, c • x, w] = 0 := by
    rw [← update_two x s v w, AlternatingMap.map_update_smul, update_two]
    rw [Matrix.detRowAlternating.map_eq_zero_of_eq ![x, s, x, w] (i := 0) (j := 2) rfl
      (by decide), smul_zero]
  simpa only [update_two, h, add_zero] using
    (Matrix.detRowAlternating (R := R)).map_update_add (v := ![x, s, v, w]) 2 v (c • x)

private theorem volume_add_fourth (x s v w : Fin 4 → R) (c : R) :
    volume x s v (w + c • x) = volume x s v w := by
  unfold volume
  have h : Matrix.detRowAlternating ![x, s, v, c • x] = 0 := by
    rw [← update_three x s v w, AlternatingMap.map_update_smul, update_three]
    rw [Matrix.detRowAlternating.map_eq_zero_of_eq ![x, s, v, x] (i := 0) (j := 3) rfl
      (by decide), smul_zero]
  simpa only [update_three, h, add_zero] using
    (Matrix.detRowAlternating (R := R)).map_update_add (v := ![x, s, v, w]) 3 w (c • x)

private theorem volume_scale (x s v w : Fin 4 → R) (r : R) :
    volume (r • x) s (r • v) (r • w) = r ^ 3 * volume x s v w := by
  have h : (fun i : Fin 4 ↦ (![r, 1, r, r] : Fin 4 → R) i •
      (![x, s, v, w] : Fin 4 → Fin 4 → R) i) = ![r • x, s, r • v, r • w] := by
    ext i
    fin_cases i <;> simp
  rw [volume, volume, ← h, AlternatingMap.map_smul_univ]
  simp [Fin.prod_univ_succ, pow_succ, mul_assoc]

private theorem volume_zero_of_normal (x s v w g : Fin 4 → R) (i : Fin 4) (hi : IsUnit (g i))
    (hx : ∑ j, g j * x j = 0) (hs : ∑ j, g j * s j = 0)
    (hv : ∑ j, g j * v j = 0) (hw : ∑ j, g j * w j = 0) : volume x s v w = 0 := by
  let A : Matrix (Fin 4) (Fin 4) R := Matrix.of ![x, s, v, w]
  have hA (j : Fin 4) : ∑ l, g l * A j l = 0 := by
    fin_cases j <;> assumption
  have h := Matrix.det_updateCol_sum A i g
  have hz := Matrix.det_eq_zero_of_column_eq_zero i (A := A.updateCol i (fun k ↦ ∑ j, g j • A k j))
    (fun r ↦ by simpa [smul_eq_mul] using hA r)
  change A.det = 0
  rw [hz, smul_eq_mul, eq_comm] at h
  exact (hi.mul_left_cancel (by simpa using h : g i * A.det = g i * 0))

/-- On vectors annihilated by the normal covector `g`, changing the unit normal pivot
scales the signed volume by the corresponding components of `g`. -/
theorem volume_change_normal (x v w g : Fin 4 → R) (i h : Fin 4) (hi : IsUnit (g i))
    (hx : ∑ j, g j * x j = 0) (hv : ∑ j, g j * v j = 0) (hw : ∑ j, g j * w j = 0) :
    g i * volume x (Pi.single h 1) v w = g h * volume x (Pi.single i 1) v w := by
  let s := g i • (Pi.single h 1 : Fin 4 → R) - g h • (Pi.single i 1 : Fin 4 → R)
  have hs : ∑ j, g j * s j = 0 := by
    simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    simp_rw [← mul_left_comm (g i), ← mul_left_comm (g h), ← Finset.mul_sum]
    simp [Pi.single_apply, mul_ite, mul_comm]
  have hz := volume_zero_of_normal x s v w g i hi hx hs hv hw
  have hlin : volume x s v w = g i * volume x (Pi.single h 1) v w -
      g h * volume x (Pi.single i 1) v w := by
    unfold volume s
    rw [← update_one x 0 v w, AlternatingMap.map_update_sub,
      AlternatingMap.map_update_smul, AlternatingMap.map_update_smul]
    simp only [update_one, smul_eq_mul]
  exact sub_eq_zero.mp (hlin.symm.trans hz)

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Evaluate the adjunction form in chart `i` on two derivations. The cofactor of its normal row
is equivalent to solving `df ∧ η = volume` on any open where a partial derivative is a unit. -/
noncomputable def residueEval (n : ℕ) (a : Fin 4 → kˣ) (i : Fin 4) (x : Fin 4 → F)
    (D E : Derivation k F F) : F :=
  volume x (Pi.single i 1) (D ∘ x) (E ∘ x) / ((n : F) * algebraMap k F (a i : k))

/-- The residue evaluation is the signed volume divided by the normalizing scalar. -/
theorem residueEval_eq_volume (n : ℕ) (a : Fin 4 → kˣ) (i : Fin 4) (x : Fin 4 → F)
    (D E : Derivation k F F) : residueEval n a i x D E =
      volume x (Pi.single i 1) (D ∘ x) (E ∘ x) / ((n : F) * algebraMap k F (a i : k)) := by
  unfold residueEval
  rfl

/-- Differentiating the signed equation makes its gradient annihilate the tangent vector. -/
theorem normal_on_derivation (n : ℕ) (a : Fin 4 → kˣ) (x : Fin 4 → F)
    (h : ∑ j, algebraMap k F (a j : k) * x j ^ n = 0) (D : Derivation k F F) :
    ∑ j, ((n : F) * algebraMap k F (a j : k) * x j ^ (n - 1)) * D (x j) = 0 := by
  have h' := congrArg D h
  rw [map_sum, map_zero] at h'
  convert h' using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, D.leibniz_pow, nsmul_eq_mul]
  simp only [smul_eq_mul]
  ring

private theorem derivation_div_vector (D : Derivation k F F) (x : Fin 4 → F) {u : F}
    (hu : u ≠ 0) : (fun j ↦ D (x j / u)) = u⁻¹ • (D ∘ x) + (-u⁻¹ ^ 2 * D u) • x := by
  funext j
  simp only [D.leibniz_div, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

/-- Dividing the homogeneous ratios by `x h` changes the adjunction frame by
`(x h)^(n-4)`. This is the transition formula of the degree-`n-4` twisting sheaf. -/
theorem residueEval_transition [CharZero k] (n : ℕ) (hn : 4 ≤ n) (a : Fin 4 → kˣ) (x : Fin 4 → F)
    (i h : Fin 4) (hi : x i = 1) (hh : x h ≠ 0)
    (hx : ∑ j, algebraMap k F (a j : k) * x j ^ n = 0) (D E : Derivation k F F) :
    residueEval n a h (fun j ↦ x j / x h) D E = x h ^ (n - 4) * residueEval n a i x D E := by
  let g (j : Fin 4) := (n : F) * algebraMap k F (a j : k) * x j ^ (n - 1)
  let b (j : Fin 4) := (n : F) * algebraMap k F (a j : k)
  have hnF : (n : F) ≠ 0 := by
    rw [← map_natCast (algebraMap k F)]
    exact (_root_.map_ne_zero (algebraMap k F)).mpr (Nat.cast_ne_zero.mpr (by omega))
  have hb (j : Fin 4) : b j ≠ 0 := mul_ne_zero hnF
    ((_root_.map_ne_zero (algebraMap k F)).mpr (Units.ne_zero _))
  have hpow : n - 1 + 1 = n := by omega
  have hg (j : Fin 4) : g j * x j = (n : F) * (algebraMap k F (a j : k) * x j ^ n) := by
    dsimp [g]
    rw [mul_assoc, ← pow_succ, hpow, mul_assoc]
  have hrad : ∑ j, g j * x j = 0 := by simp only [hg, ← Finset.mul_sum, hx, mul_zero]
  have hgi : g i = b i := by simp [g, b, hi]
  have hnorm := volume_change_normal x (D ∘ x) (E ∘ x) g i h
    (hgi ▸ (hb i).isUnit : IsUnit (g i)) hrad
    (normal_on_derivation n a x hx D) (normal_on_derivation n a x hx E)
  rw [hgi] at hnorm
  have hscale :
      volume (fun j ↦ x j / x h) (Pi.single h 1) (fun j ↦ D (x j / x h)) (fun j ↦ E (x j / x h)) =
        (x h)⁻¹ ^ 3 * volume x (Pi.single h 1) (D ∘ x) (E ∘ x) := by
    rw [derivation_div_vector D x hh, derivation_div_vector E x hh]
    have heq : (fun j ↦ x j / x h) = (x h)⁻¹ • x := by ext j; simp [div_eq_inv_mul]
    rw [heq]
    have hfirst (s v w : Fin 4 → F) (r : F) :
        volume (r • x) s v w = r * volume x s v w := by
      have hu (y : Fin 4 → F) : Function.update ![x, s, v, w] 0 y = ![y, s, v, w] := by
        ext j
        fin_cases j <;> rfl
      simpa only [volume, hu, smul_eq_mul] using
        (Matrix.detRowAlternating (R := F)).map_update_smul (v := ![x, s, v, w]) 0 r x
    change volume ((x h)⁻¹ • x) _ _ _ = _
    rw [hfirst, volume_add_fourth, volume_add_third, ← hfirst, volume_scale]
  change volume (fun j ↦ x j / x h) (Pi.single h 1) (fun j ↦ D (x j / x h))
    (fun j ↦ E (x j / x h)) / b h = x h ^ (n - 4) * (_ / b i)
  rw [hscale, inv_pow]
  field_simp [hh, hb]
  have hn' : n - 1 = n - 4 + 3 := by omega
  have hg' : g h = b h * x h ^ (n - 1) := rfl
  rw [hg', hn', pow_add] at hnorm
  linear_combination hnorm

end AbcDConjecture.Plane.Adjunction
