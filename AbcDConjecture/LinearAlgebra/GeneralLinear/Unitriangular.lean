/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.LinearAlgebra.GeneralLinear.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Abel

/-!
# Unitriangular subgroups from root patterns

A root pattern is a strict partial order on the indices. A matrix fits a pattern if it agrees with
the identity outside the positions allowed by that order.
-/

@[expose] public section

noncomputable section

open Matrix

namespace AbcDConjecture.LinearAlgebra.GeneralLinear

/-- A strict partial order on the indices of a square matrix. -/
@[ext] structure Pattern (n : ℕ) where
  lt : Fin n → Fin n → Prop
  irrefl (i) : ¬lt i i
  trans {i j k} : lt i j → lt j k → lt i k

namespace Pattern

variable {n : ℕ} (r : Pattern n)

lemma ne {i j} (h : r.lt i j) : i ≠ j := by
  rintro rfl
  exact r.irrefl _ h

/-- Pull back the strict order on a preordered type. -/
def ofLT {ι : Type*} [Preorder ι] (f : Fin n → ι) : Pattern n where
  lt i j := f i < f j
  irrefl _ := lt_irrefl _
  trans := lt_trans

@[simp] lemma ofLT_lt {ι : Type*} [Preorder ι] (f : Fin n → ι) (i j) :
    (ofLT f).lt i j ↔ f i < f j := .rfl

/-- The pattern allowing every position strictly above the diagonal. -/
def full (n : ℕ) : Pattern n := ofLT id

@[simp] lemma full_lt (i j) : (full n).lt i j ↔ i < j := .rfl

/-- The pattern obtained by reversing the relation. -/
def op : Pattern n where
  lt i j := r.lt j i
  irrefl := r.irrefl
  trans h h' := r.trans h' h

@[simp] lemma op_lt (i j) : r.op.lt i j ↔ r.lt j i := .rfl
@[simp] lemma op_op : r.op.op = r := rfl

/-- The number of predecessors of an index in the pattern. -/
def rank (i : Fin n) : ℕ := ({j | r.lt j i} : Set (Fin n)).ncard

lemma rank_lt {i j} (h : r.lt i j) : r.rank i < r.rank j :=
  Set.ncard_lt_ncard ⟨fun _ h' => r.trans h' h, fun e => r.irrefl _ (e h)⟩

lemma wellFounded : WellFounded r.lt :=
  Subrelation.wf (fun {_ _} => r.rank_lt) (measure r.rank).wf

open Classical in
/-- The indices strictly between `i` and `j` in the pattern. -/
def between (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => r.lt i k ∧ r.lt k j

@[simp] lemma mem_between (i j k) : k ∈ r.between i j ↔ r.lt i k ∧ r.lt k j := by
  simp [between]

lemma between_empty {i j} (h : ¬r.lt i j) : r.between i j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun k hk =>
    let ⟨hik, hkj⟩ := (r.mem_between i j k).mp hk
    h (r.trans hik hkj)

variable {R : Type*} [CommRing R]

/-- The matrix equals the identity at every position not allowed by the pattern. -/
def Fits (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ ⦃i j⦄, ¬r.lt i j → A i j = (1 : Matrix (Fin n) (Fin n) R) i j

lemma fits_one : r.Fits (1 : Matrix (Fin n) (Fin n) R) := fun _ _ _ => rfl

namespace Fits

variable {r} {A B : Matrix (Fin n) (Fin n) R}

lemma diag (ha : r.Fits A) (i) : A i i = 1 := by
  rw [ha (r.irrefl i), one_apply_eq]

private lemma prod_aux (ha : r.Fits A) (i j)
    (hb : ∀ k, r.lt i k → ¬r.lt k j → B k j = (1 : Matrix (Fin n) (Fin n) R) k j) :
    (A * B) i j = A i j + B i j - (1 : Matrix (Fin n) (Fin n) R) i j +
      ∑ k ∈ r.between i j, A i k * B k j := by
  have hAB : A * B = A + B - 1 + (A - 1) * (B - 1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]
    abel
  rw [hAB, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  classical
  rw [between, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  split
  next h => simp [r.ne h.1, r.ne h.2]
  next h =>
    by_cases l : r.lt i k
    · rw [hb k l (fun l' => h ⟨l, l'⟩), sub_self, mul_zero]
    · rw [ha l, sub_self, zero_mul]

lemma mul (ha : r.Fits A) (hb : r.Fits B) : r.Fits (A * B) := by
  intro i j h
  rw [ha.prod_aux i j (fun _ _ l => hb l), ha h, hb h, r.between_empty h]
  simp

lemma of_mul (ha : r.Fits A) (hab : r.Fits (A * B)) : r.Fits B := by
  intro i j
  induction i using r.op.wellFounded.induction with
  | h i ih =>
    intro hij
    have t := ha.prod_aux (B := B) i j ih
    rw [hab hij, ha hij, r.between_empty hij] at t
    simpa using t.symm

lemma det (ha : r.Fits A) : A.det = 1 := by
  have h : BlockTriangular A r.rank := by
    intro i j hij
    rw [ha (fun l => lt_asymm hij (r.rank_lt l))]
    exact one_apply_ne (ne_of_apply_ne _ hij.ne')
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have hBlock : A.toSquareBlock r.rank a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change r.rank i = a at hi
    change r.rank j = a at hj
    rw [one_apply]
    change A i j = _
    rw [ha (fun l => (r.rank_lt l).ne (hi.trans hj.symm))]
    simp [one_apply]
  rw [hBlock, det_one]

end Fits

/-- The subgroup whose underlying matrices fit the given pattern. -/
def grp (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | r.Fits g.val}
  one_mem' := r.fits_one
  mul_mem' := Fits.mul
  inv_mem' {g} h := Fits.of_mul h (by rw [Units.mul_inv]; exact r.fits_one)

lemma mem_grp (g : GL (Fin n) R) : g ∈ r.grp R ↔ r.Fits g.val := .rfl

end Pattern

namespace Gn

variable {m n : ℕ} {R : Type} [CommRing R]

/-- The full upper unitriangular subgroup. -/
abbrev N (n : ℕ) (R : Type*) [CommRing R] := (Pattern.full n).grp R

lemma mem_N (g : GL (Fin n) R) :
    g ∈ N n R ↔ ∀ ⦃i j⦄, j ≤ i → g i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  simp [N, Pattern.mem_grp, Pattern.Fits]

@[simp] lemma tinv_perm (w : Equiv.Perm (Fin n)) : tinv (perm R w) = perm R w := by
  apply Units.ext
  rw [val_tinv, ← map_inv, val_perm, inv_inv, transpose_permMatrix, val_perm]

@[simp] lemma tinv_w0 : tinv (w0 n R) = w0 n R := tinv_perm _

end Gn

end AbcDConjecture.LinearAlgebra.GeneralLinear
