/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Diagonal, permutation, and inverse-transpose matrices

Diagonal and permutation matrices give elements of the general linear group, and inverse transpose
gives a multiplicative involution.
-/

@[expose] public section

noncomputable section

open Matrix

namespace AbcDConjecture.LinearAlgebra.GeneralLinear

namespace Gn

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- The permutation matrix sending the basis vector indexed by `j` to the one indexed by `w j`. -/
def perm (R : Type) [CommRing R] : Equiv.Perm (Fin n) →* GL (Fin n) R :=
  Matrix.permMatrixHom.toHomUnits

/-- The underlying matrix of `perm R w` is the permutation matrix of `w⁻¹`. EOF -/
lemma val_perm (w : Equiv.Perm (Fin n)) :
    (perm R w).val = (w⁻¹).permMatrix R := rfl

/-- A permutation matrix has a single `1` in column `j`, at row `w j`. -/
lemma perm_apply (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    perm R w i j = if i = w j then 1 else 0 := by
  simp [val_perm, Equiv.symm_apply_eq]

/-- The permutation matrix that reverses the order of the basis vectors. -/
def w0 (n : ℕ) (R : Type) [CommRing R] : GL (Fin n) R :=
  perm R Fin.revPerm

/-- The reversal matrix is its own inverse. -/
@[simp] lemma inv_w0 : (w0 n R)⁻¹ = w0 n R := by
  rw [w0, ← map_inv]
  rfl

/-- The invertible diagonal matrix with the given units as diagonal entries. -/
def diag : (Fin n → Rˣ) →* GL (Fin n) R :=
  (Units.map (Matrix.diagonalRingHom (Fin n) R).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

/-- The underlying matrix of `diag a` has diagonal entries given by the values of `a`. -/
@[simp] lemma val_diag (a : Fin n → Rˣ) :
    (diag a).val = diagonal (fun i => (a i).val) := rfl

/-- The determinant of an invertible diagonal matrix is the product of its diagonal units. -/
@[simp] lemma det_diag (a : Fin n → Rˣ) : GeneralLinearGroup.det (diag a) = ∏ i, a i := by
  apply Units.ext
  simp [GeneralLinearGroup.det]

/-- The inverse-transpose automorphism of the general linear group. -/
def tinv : GL (Fin n) R ≃* GL (Fin n) R :=
  ((Units.mapEquiv (Matrix.transposeRingEquiv (Fin n) R).toMulEquiv).trans
    Units.opEquiv).trans (MulEquiv.inv' (GL (Fin n) R)).symm

/-- The underlying matrix of `tinv g` is the transpose of the underlying matrix of `g⁻¹`. -/
@[simp] lemma val_tinv (g : GL (Fin n) R) : (tinv g).val = (g⁻¹).valᵀ := rfl

/-- The inverse-transpose automorphism is its own inverse. -/
@[simp] lemma tinv_symm : tinv.symm = (tinv : GL (Fin n) R ≃* GL (Fin n) R) := rfl

/-- Applying inverse-transpose twice gives the original matrix. -/
@[simp] lemma tinv_tinv (g : GL (Fin n) R) : tinv (tinv g) = g := rfl

/-- The determinant of the inverse transpose is the inverse of the original determinant. -/
@[simp] theorem det_tinv (g : GL (Fin n) R) :
    GeneralLinearGroup.det (tinv g) = (GeneralLinearGroup.det g)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  exact Matrix.det_transpose _

/-- The inverse transpose of a scalar matrix inverts its scalar. -/
@[simp] theorem tinv_scalar (x : Rˣ) :
    tinv (GeneralLinearGroup.scalar (Fin n) x) = GeneralLinearGroup.scalar (Fin n) x⁻¹ := by
  rw [map_inv]
  apply Units.ext
  rw [val_tinv, ← map_inv]
  exact diagonal_transpose _

variable (f : R →+* S)

/-- Mapping a permutation matrix preserves its permutation. -/
theorem map_perm (w : Equiv.Perm (Fin n)) :
    GeneralLinearGroup.map f (perm R w) = perm S w := by
  apply Units.ext
  rw [GeneralLinearGroup.val_map_apply, val_perm, val_perm]
  exact PEquiv.map_toMatrix f _

end Gn
end AbcDConjecture.LinearAlgebra.GeneralLinear
