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
public import AbcDConjecture.LinearAlgebra.GeneralLinear.Unitriangular
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.OrderDual
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Prod.Lex.Basic

/-!
# Gaussian elimination and Bruhat decomposition

A single pivoting lemma underlies Bruhat, Cartan and Iwasawa decomposition at a finite place.
For a pair of row and column operation groups with a suitable pivot criterion, any rectangular
matrix reduces to a weighted partial permutation matrix.
-/

@[expose] public section

noncomputable section

open Matrix

namespace AbcDConjecture.LinearAlgebra.GeneralLinear.Elimination

variable {F : Type} [Field F] {m n : ℕ}

/-- Shear clearing a column or row (after transpose). -/
def op (i : Fin m) (z : Fin m → F) : Matrix (Fin m) (Fin m) F :=
  of fun r c => if c = i ∧ r ≠ i then z r else 0

lemma op_apply (i : Fin m) (z : Fin m → F) (r c : Fin m) :
    op i z r c = if c = i ∧ r ≠ i then z r else 0 := rfl

lemma op_mul (i : Fin m) (z : Fin m → F) (A : Matrix (Fin m) (Fin n) F) (r c) :
    (op i z * A) r c = if r = i then 0 else z r * A i c := by
  by_cases h : r = i <;> simp [Matrix.mul_apply, op_apply, h]

lemma op_sq (i : Fin m) (z : Fin m → F) : op i z * op i z = 0 := by
  ext
  simp [op_mul, op_apply]

/-- The left operation clearing entries below and above the pivot in its column. -/
def left (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) : GL (Fin m) F :=
  let x := op i (fun r => A r j / A i j)
  ⟨1 - x, 1 + x, by simp [mul_add, sub_mul, x, op_sq], by simp [mul_sub, add_mul, x, op_sq]⟩

/-- The right operation clearing entries to either side of the pivot in its row. -/
def right (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) : GL (Fin n) F :=
  Gn.tinv ((left Aᵀ j i)⁻¹)

lemma val_left (A : Matrix (Fin m) (Fin n) F) (i j) :
    (left A i j).val = 1 - op i (fun r => A r j / A i j) := rfl

lemma val_left_inv (A : Matrix (Fin m) (Fin n) F) (i j) :
    ((left A i j)⁻¹).val = 1 + op i (fun r => A r j / A i j) := rfl

lemma val_right (A : Matrix (Fin m) (Fin n) F) (i j) :
    (right A i j).val = 1 - (op j fun c => A i c / A i j)ᵀ := by
  simp only [right, Gn.val_tinv, inv_inv, val_left, transpose_sub, transpose_one, transpose_apply]

/-- Apply both operations to clear the pivot row and column. -/
def clearPivot (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) F :=
  (left A i j).val * A * (right A i j).val

lemma mul_transpose_op (A : Matrix (Fin m) (Fin n) F) (j : Fin n) (z : Fin n → F) (r c) :
    (A * (op j z)ᵀ) r c = if c = j then 0 else z c * A r j := by
  rw [← transpose_apply (A * (op j z)ᵀ) c r, transpose_mul, transpose_transpose, op_mul,
    transpose_apply]

lemma clearPivot_apply {A : Matrix (Fin m) (Fin n) F} {i j} (h : A i j ≠ 0) (r c) :
    clearPivot A i j r c =
    if r = i ∧ c = j then A i j else A r c - (A r j * A i c / A i j) := by
  rw [clearPivot, val_left, val_right, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_one]
  simp only [Matrix.sub_apply, op_mul, mul_transpose_op]
  by_cases hr : r = i <;> by_cases hc : c = j <;> simp [hr, hc, h, div_mul_eq_mul_div]

/-- A nonzero entry that is the only nonzero entry in its row and column. -/
structure Isolated (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  row : ∀ ⦃c⦄, c ≠ j → A i c = 0
  col : ∀ ⦃r⦄, r ≠ i → A r j = 0

/-- A nonzero entry that still needs its row or column cleared. -/
structure Bad (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) : Prop where
  ne : A i j ≠ 0
  not_iso : ¬ Isolated A i j

variable {A : Matrix (Fin m) (Fin n) F} {i r : Fin m} {j c : Fin n}

lemma Bad.row (h : Bad A i j) (hc : A i c ≠ 0) : Bad A i c :=
  if e : j = c then e ▸ h else ⟨hc, fun hi => h.ne (hi.row e)⟩

lemma Bad.col (h : Bad A i j) (hr : A r j ≠ 0) : Bad A r j :=
  if e : i = r then e ▸ h else ⟨hr, fun hi => h.ne (hi.col e)⟩

lemma isolated_clearPivot (h : A i j ≠ 0) : Isolated (clearPivot A i j) i j :=
  ⟨by simpa [clearPivot_apply h], fun _ hc => by simp [clearPivot_apply h, hc, h],
    fun _ hr => by simp [clearPivot_apply h, hr, h]⟩

lemma clearPivot_preserves (h : Bad A i j) (hrc : Isolated A r c) :
    Isolated (clearPivot A i j) r c := by
  have hr : i ≠ r := by
    rintro rfl
    exact (h.row hrc.ne).not_iso hrc
  have hc : j ≠ c := by
    rintro rfl
    exact (h.col hrc.ne).not_iso hrc
  constructor
  · simpa [clearPivot_apply h.ne, hr.symm, hrc.row hc] using hrc.ne
  · intro c' hc'
    simp [clearPivot_apply h.ne, hr.symm, hrc.row hc, hrc.row hc']
  · intro r' hr'
    simp [clearPivot_apply h.ne, hc.symm, hrc.col hr, hrc.col hr']

/-- Every nonzero entry is isolated. -/
def Reduced (A : Matrix (Fin m) (Fin n) F) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → Isolated A i j

/-- Whenever a matrix has a non-isolated nonzero entry, the groups can clear some such entry. -/
def Pivotable (H : Subgroup (GL (Fin m) F)) (K : Subgroup (GL (Fin n) F)) : Prop :=
  ∀ A : Matrix (Fin m) (Fin n) F, (∃ i j, Bad A i j) →
    ∃ i j, Bad A i j ∧ left A i j ∈ H ∧ right A i j ∈ K

lemma Pivotable.exists_reduced {H : Subgroup (GL (Fin m) F)} {K : Subgroup (GL (Fin n) F)}
    (h : Pivotable H K) (A : Matrix (Fin m) (Fin n) F) :
    ∃ x ∈ H, ∃ y ∈ K, Reduced (x.val * A * y.val) := by
  let s (B : Matrix (Fin m) (Fin n) F) : Set (Fin m × Fin n) := {ij | Isolated B ij.1 ij.2}
  let S := {t | ∃ x ∈ H, ∃ y ∈ K, t = s (x.val * A * y.val)}
  obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hmax⟩ := S.toFinite.exists_maximal
    ⟨_, 1, H.one_mem, 1, K.one_mem, rfl⟩
  let B := x.val * A * y.val
  refine ⟨x, hx, y, hy, ?_⟩
  intro r c hne
  by_contra hn
  obtain ⟨i, j, hij, hL, hR⟩ := h B ⟨r, c, hne, hn⟩
  have hS : s (clearPivot B i j) ∈ S :=
    ⟨_, H.mul_mem hL hx, _, K.mul_mem hy hR, by
      simp [clearPivot, B, Matrix.mul_assoc]⟩
  have he : s (clearPivot B i j) ⊆ s B :=
    hmax hS (fun _ => clearPivot_preserves hij)
  exact hij.not_iso (he (a := (i, j)) (isolated_clearPivot hij.ne))

lemma exists_perm_term (g : GL (Fin n) F) : ∃ w : Equiv.Perm (Fin n), ∀ j, g (w j) j ≠ 0 := by
  have h := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_apply] at h
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨w, fun j h0 => hw ?_⟩
  rw [Finset.prod_eq_zero (f := fun i => g (w i) i) (Finset.mem_univ j) h0, smul_zero]

lemma Reduced.monomial {g : GL (Fin n) F} (h : Reduced g.val) :
    ∃ a w, g = Gn.diag a * Gn.perm F w := by
  obtain ⟨w, hw⟩ := exists_perm_term g
  refine ⟨fun i => Units.mk0 _ (hw (w.symm i)), w, Units.ext ?_⟩
  ext i j
  rw [Units.val_mul, Gn.val_diag, diagonal_mul, Gn.perm_apply]
  split
  next e => simp [e]
  next e => rw [mul_zero]; exact (h (hw j)).col e

lemma Pivotable.decomp {H K : Subgroup (GL (Fin n) F)} (h : Pivotable H K) (g : GL (Fin n) F) :
    ∃ x ∈ H, ∃ y ∈ K, ∃ a w, g = x * Gn.diag a * Gn.perm F w * y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_reduced g.val
  obtain ⟨a, w, he⟩ := Reduced.monomial (g := x * g * y) hxy
  exact ⟨_, H.inv_mem hx, _, K.inv_mem hy, a, w, by
    rw [mul_assoc _ (Gn.diag a), ← he]
    simp [mul_assoc]⟩

lemma left_mem_N (hi : ∀ r, i < r → A r j = 0) : left A i j ∈ Gn.N m F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_left, Matrix.sub_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hi r (lt_of_le_of_ne hs h.symm)]
  · simp

lemma right_mem_N (hj : ∀ c, c < j → A i c = 0) : right A i j ∈ Gn.N n F := by
  rw [Gn.mem_N]
  intro r s hs
  rw [val_right, Matrix.sub_apply, transpose_apply, op_apply]
  split
  next h =>
    rcases h with ⟨rfl, h⟩
    simp [hj s (lt_of_le_of_ne hs h)]
  · simp

lemma exists_best {α : Type} [LinearOrder α] (f : Fin m → Fin n → α)
    (h : ∃ i j, Bad A i j) :
    ∃ i j, Bad A i j ∧
      (∀ r, A r j ≠ 0 → f r j ≤ f i j) ∧ (∀ c, A i c ≠ 0 → f i c ≤ f i j) := by
  obtain ⟨i, j, h⟩ := h
  obtain ⟨⟨i, j⟩, hij, hb⟩ := Set.exists_max_image {ij : Fin m × Fin n | Bad A ij.1 ij.2}
    (fun ij => f ij.1 ij.2) (Set.toFinite _) ⟨(i, j), h⟩
  change Bad A i j at hij
  exact ⟨i, j, hij, fun r h => hb (r, j) (hij.col h), fun c h => hb (i, c) (hij.row h)⟩

lemma pivotable_N {K : Subgroup (GL (Fin n) F)} {α : Type} [LinearOrder α]
    (f : Matrix (Fin m) (Fin n) F → Fin m → Fin n → α)
    (hf : ∀ A i j, A i j ≠ 0 → (∀ c, A i c ≠ 0 → f A i c ≤ f A i j) → right A i j ∈ K) :
    Pivotable (Gn.N m F) K := by
  intro A h
  obtain ⟨i, j, hij, hL, hR⟩ := exists_best (fun i j => toLex (i, f A i j)) h
  refine ⟨i, j, hij, left_mem_N ?_, hf _ _ _ hij.ne ?_⟩
  · intro r hr
    by_contra hn
    exact hr.not_ge (Prod.Lex.toLex_le_toLex'.mp (hL r hn)).1
  · intro c hc
    exact (Prod.Lex.toLex_le_toLex'.mp (hR c hc)).2 rfl

lemma pivotable_bruhat : Pivotable (Gn.N m F) (Gn.N n F) :=
  pivotable_N (fun _ _ j => OrderDual.toDual j) fun _ _ _ _ h =>
    right_mem_N fun c hc => by_contra fun hn => hc.not_ge (h c hn)

end AbcDConjecture.LinearAlgebra.GeneralLinear.Elimination

namespace AbcDConjecture.LinearAlgebra.GeneralLinear.Gn

variable {F : Type} [Field F] {n : ℕ}

/-- Bruhat decomposition over any field. -/
theorem bruhat (g : GL (Fin n) F) :
    ∃ x ∈ N n F, ∃ y ∈ N n F, ∃ a w, g = x * diag a * perm F w * y :=
  Elimination.pivotable_bruhat.decomp g

end AbcDConjecture.LinearAlgebra.GeneralLinear.Gn
