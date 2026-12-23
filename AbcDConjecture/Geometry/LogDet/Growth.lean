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
public import AbcDConjecture.Geometry.LogDet.Rows
public import Mathlib.LinearAlgebra.Dimension.Finrank
import AbcDConjecture.Geometry.LogDet.Descent
import AbcDConjecture.Geometry.LogDet.Diagonal
import AbcDConjecture.Geometry.LogDet.Relation
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Derivation.Basic

/-! # Strict growth of the differentiated relation space -/

public section

open scoped BigOperators

namespace AbcDConjecture.LogDet

variable {k K J H : Type*} [Field k] [Field K] [Algebra k K]

private theorem row_cons (D : H → Derivation k K K) (x : J → K) (c : J → k)
    (h : H) (w : List H) :
    row D x c (h :: w) = fun i ↦ D h (row D x c w i) := by
  funext i
  exact ((D h).map_smul (c i) _).symm

variable [Fintype J]

private theorem finrank_filtration_zero (D : H → Derivation k K K) (x : J → K)
    (hx : ∀ i, x i ≠ 0) :
    Module.finrank K (filtration D x 0) = Module.finrank k (relations k x) := by
  let T : (J → K) →ₗ[K] (J → K) :=
    { toFun := fun v i ↦ v i * x i
      map_add' := fun v w ↦ funext fun i ↦ add_mul (v i) (w i) (x i)
      map_smul' := fun a v ↦ funext fun i ↦ mul_assoc a (v i) (x i) }
  have hT : Function.Injective T := by
    intro v w hvw
    exact funext fun i ↦ mul_right_cancel₀ (hx i) (congrFun hvw i)
  let f := ((T.restrictScalars k).comp (Pi.algebraMap J k K)).comp (relations k x).subtype
  have hf (c : relations k x) : row D x c [] = f c := by
    funext i
    exact Algebra.smul_def (c.val i) (x i)
  -- Extending the basis coordinates to `K` and weighting by `x` preserve independence.
  let e := Module.finBasis k (relations k x)
  let v := fun j ↦ f (e j)
  have hbase : LinearIndependent K (fun j ↦ algebraMap k K ∘ (e j).val) :=
    linearIndependent_algebraMap_comp_iff.mpr
      (e.linearIndependent.map' (relations k x).subtype (Submodule.ker_subtype _))
  have hv : LinearIndependent K v := hbase.map' T (LinearMap.ker_eq_bot.mpr hT)
  have hspan : filtration D x 0 = Submodule.span K (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨c, hc, w, hw, rfl⟩
      obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      rw [hf ⟨c, hc⟩, ← e.sum_repr ⟨c, hc⟩, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [map_smul]
      exact (Submodule.span K (Set.range v)).smul_of_tower_mem _
        (Submodule.subset_span (Set.mem_range_self j : v j ∈ Set.range v))
    · rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨(e j).val, (e j).property, [], Nat.zero_le _, hf (e j)⟩
  rw [hspan, finrank_span_eq_card hv, Fintype.card_fin]

private theorem filtration_sum_eq_zero (D : H → Derivation k K K) (x : J → K)
    (l : ℕ) (v : J → K) (hv : v ∈ filtration D x l) : ∑ i, v i = 0 := by
  have hrow (c : J → k) (hc : c ∈ relations k x) (w : List H) :
      ∑ i, row D x c w i = 0 := by
    induction w with
    | nil =>
        rwa [relations, LinearMap.mem_ker, Fintype.linearCombination_apply] at hc
    | cons h w ih =>
        rw [row_cons, ← map_sum (D h), ih, map_zero]
  let s := Fintype.linearCombination K (fun _ : J ↦ (1 : K))
  have h (w : J → K) : s w = ∑ i, w i := by
    simp [s, Fintype.linearCombination_apply, smul_eq_mul]
  rw [← h, ← LinearMap.mem_ker]
  refine Submodule.span_le.mpr ?_ hv
  rintro _ ⟨c, hc, w, _, rfl⟩
  exact LinearMap.mem_ker.mpr ((h _).trans (hrow c hc w))

private theorem filtration_stable_of_eq (D : H → Derivation k K K) (x : J → K)
    (l : ℕ) (heq : filtration D x l = filtration D x (l + 1))
    (h : H) (v : J → K) (hv : v ∈ filtration D x l) :
    (fun i ↦ D h (v i)) ∈ filtration D x l := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨c, hc, w, hw, rfl⟩ := hu
      rw [heq, ← row_cons]
      exact Submodule.subset_span ⟨c, hc, h :: w, Nat.succ_le_succ hw, rfl⟩
  | zero =>
      rw [show (fun i : J ↦ D h ((0 : J → K) i)) = 0 from funext fun _ ↦ map_zero (D h)]
      exact (filtration D x l).zero_mem
  | add u w _ _ hu hw =>
      rw [show (fun i ↦ D h ((u + w) i)) = (fun i ↦ D h (u i)) + (fun i ↦ D h (w i))
        from funext fun i ↦ map_add (D h) (u i) (w i)]
      exact (filtration D x l).add_mem hu hw
  | smul a u hu hdu =>
      have he : (fun i ↦ D h ((a • u) i)) =
          a • (fun i ↦ D h (u i)) + D h a • u := by
        funext i
        simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_comm (D h a)] using
          (D h).leibniz a (u i)
      rw [he]
      exact (filtration D x l).add_mem ((filtration D x l).smul_mem a hdu)
        ((filtration D x l).smul_mem (D h a) hu)

/-- The only stationary stage of the differentiated filtration is the zero-sum hyperplane. -/
theorem filtration_growth {k K J H : Type*} [Field k] [Field K]
    [Algebra k K] [Fintype J] [Nonempty J] (x : J → K) (hx : ∀ i, x i ≠ 0)
    (hs : ∑ i, x i = 0) (hsub : NoVanishingSubsum Finset.univ x) (D : H → Derivation k K K)
    (hc : ∀ z : K, (∀ h, D h z = 0) → z ∈ Set.range (algebraMap k K)) :
    Module.finrank K (filtration D x 0) = Module.finrank k (relations k x) ∧
      (∀ l, ∀ v ∈ filtration D x l, ∑ i, v i = 0) ∧
      ∀ l, Module.finrank K (filtration D x l) < Fintype.card J - 1 →
        filtration D x l < filtration D x (l + 1) := by
  classical
  refine ⟨finrank_filtration_zero D x hx, filtration_sum_eq_zero D x, ?_⟩
  intro l hl
  refine lt_of_le_of_ne (Submodule.span_mono ?_) ?_
  · rintro _ ⟨c, hc, w, hw, rfl⟩
    exact ⟨c, hc, w, hw.trans (Nat.le_succ l), rfl⟩
  intro heq
  let U := filtration D x l
  let B : LinearMap.BilinForm K (J → K) := dotProductBilin K K
  let A := B.orthogonal U
  have hB : B.Nondegenerate := by
    constructor <;> intro v hv <;> funext i
    · simpa [B, dotProductBilin_apply_apply, dotProduct_single] using hv (Pi.single i 1)
    · simpa [B, dotProductBilin_apply_apply, single_dotProduct] using hv (Pi.single i 1)
  have horth (b : J → K) : b ∈ A ↔ ∀ v ∈ U, ∑ i, v i * b i = 0 := by
    simp only [A, LinearMap.BilinForm.mem_orthogonal_iff, B, dotProductBilin_apply_apply,
      dotProduct]
  -- The Leibniz rule makes the annihilator stable as well as the row space.
  have hA : ∀ h, ∀ b ∈ A, (fun i ↦ D h (b i)) ∈ A := by
    intro h b hb
    rw [horth] at hb ⊢
    intro v hv
    have hzero := congrArg (D h) (hb v hv)
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, map_zero] at hzero
    have hd := hb _ (filtration_stable_of_eq D x l heq h v hv)
    have hsum : ∑ i, b i * D h (v i) = 0 := by
      simpa only [mul_comm (b _)] using hd
    simpa only [hsum, add_zero] using hzero
  have hspan := span_constant_of_stable D hc A hA
  have hscalar : A ≤ Submodule.span K ({(1 : J → K)} : Set (J → K)) := by
    rw [← hspan]
    refine Submodule.span_le.mpr ?_
    rintro b ⟨hb, hbconst⟩
    choose a ha using hbconst
    -- Orthogonality to the order-zero rows makes `a` a diagonal stabilizer.
    have hdiag (c : J → k) (hcr : c ∈ relations k x) :
        (fun i ↦ a i * c i) ∈ relations k x := by
      rw [relations, LinearMap.mem_ker, Fintype.linearCombination_apply]
      have hmem : row D x c [] ∈ U :=
        Submodule.subset_span ⟨c, hcr, [], Nat.zero_le _, rfl⟩
      simpa only [row, List.foldr_nil, ← ha, Algebra.smul_def, map_mul, mul_assoc,
        mul_left_comm, mul_comm] using (horth b).mp hb _ hmem
    obtain ⟨r, hr⟩ := diagonal_constant x hs hsub a hdiag
    exact Submodule.mem_span_singleton.mpr ⟨algebraMap k K r, funext fun i ↦ by
      simpa [← ha i] using congrArg (algebraMap k K) (hr i).symm⟩
  have hone : (1 : J → K) ≠ 0 := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact fun h ↦ one_ne_zero (congrFun h j)
  have hdim : Module.finrank K A ≤ 1 :=
    (Submodule.finrank_mono hscalar).trans (finrank_span_singleton hone).le
  rw [LinearMap.BilinForm.finrank_orthogonal hB U, Module.finrank_pi] at hdim
  change Fintype.card J - Module.finrank K (filtration D x l) ≤ 1 at hdim
  omega

end AbcDConjecture.LogDet
