/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

/-! # The four-row determinant under simultaneous rescaling in Theorem 7.1 -/

namespace AbcDConjecture.Extended

/-- For the surface jet in the proof of Theorem 7.1, rescaling the coefficient tuple and the two
logarithmic derivations gives the stated determinant character (before removing the common volume
factor). -/
public theorem second_jet_det_rescale
    {k F : Type*} [Field k] [Field F] [Algebra k F] (D : Fin 2 → Derivation k F F)
    (i j : Fin 2) (x : Fin 4 → F) (h b : F) :
    let y := b • x
    let D' := fun l ↦ h • D l
    (Matrix.of ![y, (fun a ↦ D' 0 (y a)), (fun a ↦ D' 1 (y a)),
      (fun a ↦ D' i (D' j (y a)))]).det = b ^ 4 * h ^ 4 *
        (Matrix.of ![x, (fun a ↦ D 0 (x a)), (fun a ↦ D 1 (x a)),
          (fun a ↦ D i (D j (x a)))]).det := by
  intro y D'
  have hfirst (l : Fin 2) (a : Fin 4) :
      D' l (y a) = (h * D l b) * x a + (h * b) * D l (x a) := by
    change h * D l (b * x a) = _
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  have hsecond (a : Fin 4) :
      D' i (D' j (y a)) = (h * D i (h * D j b)) * x a +
        (h ^ 2 * D j b) * D i (x a) + (h * D i (h * b)) * D j (x a) +
        (h ^ 2 * b) * D i (D j (x a)) := by
    change h * D i (D' j (y a)) = _
    rw [hfirst, map_add]
    simp only [Derivation.leibniz, smul_eq_mul]
    ring
  let A : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of ![x, (fun a ↦ D 0 (x a)), (fun a ↦ D 1 (x a)), (fun a ↦ D i (D j (x a)))]
  let B : Matrix (Fin 4) (Fin 4) F :=
    Matrix.of ![y, (fun a ↦ D' 0 (y a)), (fun a ↦ D' 1 (y a)), (fun a ↦ D' i (D' j (y a)))]
  -- If `i = j`, both contributions to that first-derivative row are added.
  let c (l : Fin 2) : F :=
    (if i = l then h ^ 2 * D j b else 0) + (if j = l then h * D i (h * b) else 0)
  let T : Matrix (Fin 4) (Fin 4) F := Matrix.of ![
    ![b, 0, 0, 0], ![h * D 0 b, h * b, 0, 0], ![h * D 1 b, 0, h * b, 0],
    ![h * D i (h * D j b), c 0, c 1, h ^ 2 * b]]
  have hmul : B = T * A := by
    ext r a
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases r <;>
      simp only [A, B, T, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero',
        Matrix.cons_val_succ', zero_mul, add_zero]
    · rfl
    · exact hfirst 0 a
    · exact hfirst 1 a
    · rw [hsecond]
      fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [c] <;> ring
  have htri : T.IsLowerTriangular := by
    intro r s hrs
    change r < s at hrs
    fin_cases r <;> fin_cases s <;> first | rfl | (exfalso; revert hrs; decide)
  have hdet : T.det = b ^ 4 * h ^ 4 := by
    rw [Matrix.det_of_isLowerTriangular T htri, Fin.prod_univ_four]
    change b * (h * b) * (h * b) * (h ^ 2 * b) = _
    ring
  change B.det = b ^ 4 * h ^ 4 * A.det
  rw [hmul, Matrix.det_mul, hdet]

end AbcDConjecture.Extended
