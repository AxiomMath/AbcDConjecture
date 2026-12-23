/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Descent.BinaryForms
public import AbcDConjecture.Geometry.Plane.Parameter
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Identities.RootCount
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! # Pulling back marks and height along a rational map of parameter lines -/

public section

open AbcDConjecture.Vojta.Unbounded.Four Polynomial
open scoped IntermediateField

namespace AbcDConjecture.Plane.Descent

variable {K F ι : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] [Fintype ι] [Nonempty ι]

omit [IsAlgClosed K] [CharZero K] in
theorem parameter_X_nonconstant : Nonconstant K (RatFunc.X : RatFunc K) := by
  rintro ⟨c, hc⟩
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X] at hc
  have h := RatFunc.algebraMap_injective K hc
  have hd := congrArg natDegree h
  simp at hd

theorem mem_marks_iff_projectiveRootSet (t : F) (ht : Nonconstant K t) (hgen : K⟮t⟯ = ⊤)
    (p : ι → Polynomial K) (hp : ∀ i, p i ≠ 0) (hr : ∀ a : K, ∃ i, (p i).eval a ≠ 0)
    (P : Place K F) :
    P ∈ marks K (fun i ↦ aeval t (p i)) ↔ P.value t ∈ projectiveRootSet p := by
  have ho i := (rational_parameter t ht hgen).2.2 P (p i) (hp i)
  simp only [marks, Set.mem_ofPred_eq, projectiveRootSet, ho]
  cases hval : P.value t with
  | none =>
    obtain ⟨j, hj⟩ := exists_degree_eq_max p
    simp only [Option.elim_none]
    constructor
    · rintro ⟨i, k, hik⟩
      by_contra! h
      rw [le_antisymm (degree_le_max p i) (h i), le_antisymm (degree_le_max p k) (h k)] at hik
      exact hik rfl
    · rintro ⟨i, hi⟩
      exact ⟨i, j, by rw [hj]; omega⟩
  | some a =>
    obtain ⟨j, hj⟩ := hr a
    have hm i : (p i).rootMultiplicity a = 0 ↔ (p i).eval a ≠ 0 := by
      rw [← Nat.le_zero, ← not_lt, rootMultiplicity_pos (hp i)]
      rfl
    simp only [Option.elim_some]
    constructor
    · rintro ⟨i, k, hik⟩
      by_contra! h
      rw [(hm i).2 (h i), (hm k).2 (h k)] at hik
      exact hik rfl
    · rintro ⟨i, hi⟩
      refine ⟨i, j, ?_⟩
      rw [(hm j).2 hj]
      exact_mod_cast mt (hm i).1 (not_not_intro hi)

/-- The marked targets of a primitive polynomial tuple have the same cardinality as its
marked places. -/
theorem projectiveRootSet_ncard (t : F) (ht : Nonconstant K t) (hgen : K⟮t⟯ = ⊤)
    (p : ι → Polynomial K) (hp : ∀ i, p i ≠ 0) (hr : ∀ a : K, ∃ i, (p i).eval a ≠ 0) :
    (projectiveRootSet p).ncard = (marks K (fun i ↦ aeval t (p i))).ncard := by
  have he := (rational_parameter t ht hgen).2.1
  have hS : (fun P : Place K F ↦ P.value t) '' marks K (fun i ↦ aeval t (p i)) =
      projectiveRootSet p := by
    ext a
    obtain ⟨P, rfl⟩ := he.2 a
    constructor
    · rintro ⟨Q, hQ, h⟩
      exact he.1 h ▸ (mem_marks_iff_projectiveRootSet t ht hgen p hp hr Q).1 hQ
    · exact fun h ↦ ⟨P, (mem_marks_iff_projectiveRootSet t ht hgen p hp hr P).2 h, rfl⟩
  rw [← hS, Set.ncard_image_of_injective _ he.1]

variable (K) in
/-- The larger degree in the reduced numerator and denominator. -/
@[expose] noncomputable def binaryDegree (w : RatFunc K) : ℕ :=
  max w.num.natDegree w.denom.natDegree

private def projectiveEval (d : ℕ) (p : Polynomial K) (a : Option K) : K :=
  a.elim (p.coeff d) p.eval

omit [IsAlgClosed K] in
private theorem num_or_denom (w : RatFunc K) (a : Option K) :
    projectiveEval (binaryDegree K w) w.num a ≠ 0 ∨
      projectiveEval (binaryDegree K w) w.denom a ≠ 0 := by
  cases a with
  | none =>
    simp only [projectiveEval, Option.elim_none]
    rcases le_total w.num.natDegree w.denom.natDegree with h | h
    · right
      rw [binaryDegree, max_eq_right h, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr w.denom_ne_zero
    · by_cases hw : w = 0
      · subst w
        simp [binaryDegree]
      · left
        rw [binaryDegree, max_eq_left h, coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hw)
  | some a =>
    by_contra! h
    obtain ⟨u, v, huv⟩ := w.isCoprime_num_denom
    have he := congrArg (fun p : Polynomial K ↦ p.eval a) huv
    simp [projectiveEval] at h
    simp [eval_add, eval_mul, h.1, h.2] at he

private theorem projectiveEval_eq_zero_iff_order
    (P : Place K (RatFunc K)) {p : Polynomial K} {d : ℕ} (hp : p ≠ 0) (hd : p.natDegree ≤ d) :
    projectiveEval d p (P.value RatFunc.X) = 0 ↔
      (P.value RatFunc.X).elim (-(d : ℤ)) (fun _ ↦ 0) <
        P.ord (algebraMap (Polynomial K) (RatFunc K) p) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap,
    (rational_parameter RatFunc.X parameter_X_nonconstant RatFunc.adjoin_X).2.2 P p hp]
  cases P.value RatFunc.X with
  | none =>
    simp only [projectiveEval, Option.elim_none, neg_lt_neg_iff, Nat.cast_lt]
    constructor
    · intro h
      refine lt_of_le_of_ne hd fun he ↦ ?_
      exact (leadingCoeff_ne_zero.mpr hp) (by simpa [← he] using h)
    · exact coeff_eq_zero_of_natDegree_lt
  | some a =>
    simpa [projectiveEval] using (rootMultiplicity_pos hp (x := a)).symm

private theorem baseline_le_order (P : Place K (RatFunc K)) {p : Polynomial K} {d : ℕ}
    (hp : p ≠ 0) (hd : p.natDegree ≤ d) :
    (P.value RatFunc.X).elim (-(d : ℤ)) (fun _ ↦ 0) ≤
      P.ord (algebraMap (Polynomial K) (RatFunc K) p) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap,
    (rational_parameter RatFunc.X parameter_X_nonconstant RatFunc.adjoin_X).2.2 P p hp]
  cases P.value RatFunc.X <;> simp; omega

omit [IsAlgClosed K] [CharZero K] in
private theorem projectiveEval_fibre (P : Place K (RatFunc K)) (w : RatFunc K) (c : K) :
    let d := binaryDegree K w
    let a := P.value RatFunc.X
    projectiveEval d (w.num - C c * w.denom) a =
      projectiveEval d w.num a - c * projectiveEval d w.denom a := by
  cases P.value RatFunc.X <;> simp [projectiveEval]

private theorem value_eq_projectiveEval [DecidableEq K] (w : RatFunc K) (hw : Nonconstant K w)
    (P : Place K (RatFunc K)) :
    let a := projectiveEval (binaryDegree K w) w.num (P.value RatFunc.X)
    let b := projectiveEval (binaryDegree K w) w.denom (P.value RatFunc.X)
    P.value w = if b = 0 then none else some (a / b) := by
  intro a b
  let d := binaryDegree K w
  let z := (P.value RatFunc.X).elim (-(d : ℤ)) (fun _ ↦ 0)
  let f := algebraMap (Polynomial K) (RatFunc K)
  have hw0 : w ≠ 0 := fun h ↦ hw ⟨0, by simp [h]⟩
  have hn := RatFunc.num_ne_zero hw0
  have hd := w.denom_ne_zero
  have hfn := RatFunc.algebraMap_ne_zero hd
  have hleA : w.num.natDegree ≤ d := le_max_left ..
  have hleB : w.denom.natDegree ≤ d := le_max_right ..
  have hax : a = 0 ↔ z < P.ord (f w.num) := projectiveEval_eq_zero_iff_order P hn hleA
  have hbx : b = 0 ↔ z < P.ord (f w.denom) := projectiveEval_eq_zero_iff_order P hd hleB
  have hla : z ≤ P.ord (f w.num) := baseline_le_order P hn hleA
  have hlb : z ≤ P.ord (f w.denom) := baseline_le_order P hd hleB
  have hf : w * f w.denom = f w.num := ((div_eq_iff hfn).mp (RatFunc.num_div_denom w)).symm
  have how : P.ord w + P.ord (f w.denom) = P.ord (f w.num) := by
    rw [← P.ord_mul hw0 hfn, hf]
  by_cases hb : b = 0
  · have ha : a ≠ 0 := (num_or_denom w (P.value RatFunc.X)).resolve_right (not_not_intro hb)
    rw [ite_eq_left hb, Place.value_eq_none_iff]
    have := hbx.mp hb
    have := mt hax.mpr ha
    omega
  · have hreg : 0 ≤ P.ord w := by have := mt hbx.mpr hb; omega
    have hr (c : K) : P.Van (w - algebraMap K (RatFunc K) c) ↔ a / b = c := by
      let u := w - algebraMap K (RatFunc K) c
      let q := w.num - C c * w.denom
      have hu : u ≠ 0 := fun h ↦ hw ⟨c, (sub_eq_zero.mp h).symm⟩
      have huq : u * f w.denom = f q := by
        simp only [u, q, sub_mul, hf, map_sub, map_mul, f, RatFunc.algebraMap_C,
          RatFunc.algebraMap_eq_C]
      have hq : q ≠ 0 := by
        intro h
        exact mul_ne_zero hu hfn (by rw [huq, h, map_zero])
      have hqd : q.natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le hleA
        ((natDegree_mul_le (p := C c)).trans (by simpa using hleB)))
      have huord : P.ord u + P.ord (f w.denom) = P.ord (f q) := by
        rw [← P.ord_mul hu hfn, huq]
      have hbz : P.ord (f w.denom) = z := by have := mt hbx.mpr hb; omega
      have hx : projectiveEval d q (P.value RatFunc.X) = a - c * b := projectiveEval_fibre P w c
      have hz : projectiveEval d q (P.value RatFunc.X) = 0 ↔ 0 < P.ord u := by
        rw [projectiveEval_eq_zero_iff_order P hq hqd]
        change z < P.ord (f q) ↔ _
        omega
      change (u = 0 ∨ 0 < P.ord u) ↔ _
      rw [or_iff_right hu, ← hz, hx, div_eq_iff hb, sub_eq_zero]
    rw [ite_eq_right hb, P.value_eq_some hreg, P.res_eq_of_van_sub ((hr (a / b)).mpr rfl)]

omit [IsAlgClosed K] [CharZero K] in
private theorem projectiveEval_substitution (p a b : Polynomial K) {d n : ℕ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) (u : Option K) :
    projectiveEval (n * d) (binaryEval n p a b) u =
      binaryEval n p (projectiveEval d a u) (projectiveEval d b u) := by
  cases u with
  | none => exact coeff_binaryEval p a b ha hb
  | some x =>
    simpa only [projectiveEval, Option.elim_some, aeval_def, Algebra.algebraMap_self, eval₂_id]
      using map_binaryEval (aeval x) n p a b

/-- Substitution of a rational map in a primitive polynomial tuple preserves primitivity,
multiplies the height by the binary degree, and pulls back exactly the marked targets. -/
theorem rational_tuple_pullback
    (w : RatFunc K) (hw : Nonconstant K w)
    (p : ι → Polynomial K)
    (hp : ∀ i, p i ≠ 0) (hr : ∀ a : K, ∃ i, (p i).eval a ≠ 0) :
    ∃ q : ι → Polynomial K, (∀ i, q i ≠ 0) ∧ (∀ a : K, ∃ i, (q i).eval a ≠ 0) ∧
      maxCoordinateDegree q = binaryDegree K w * maxCoordinateDegree p ∧
      (∀ i, algebraMap (Polynomial K) (RatFunc K) (q i) =
        (algebraMap (Polynomial K) (RatFunc K) w.denom) ^ maxCoordinateDegree p * aeval w (p i)) ∧
      marks K (fun i ↦ algebraMap (Polynomial K) (RatFunc K) (q i)) =
        {P : Place K (RatFunc K) | P.value w ∈ projectiveRootSet p} := by
  classical
  let d := binaryDegree K w
  let M := maxCoordinateDegree p
  let q i := binaryEval M (p i) w.num w.denom
  let f := algebraMap (Polynomial K) (RatFunc K)
  have ha : w.num.natDegree ≤ d := le_max_left ..
  have hb : w.denom.natDegree ≤ d := le_max_right ..
  have he (i : ι) : f (q i) = (f w.denom) ^ M * aeval w (p i) := by
    let e := IsScalarTower.toAlgHom K (Polynomial K) (RatFunc K)
    change e (binaryEval M (p i) w.num w.denom) = _
    rw [map_binaryEval]
    change binaryEval M (p i) (f w.num) (f w.denom) = _
    rw [binaryEval_finite (degree_le_max p i) _ (RatFunc.algebraMap_ne_zero w.denom_ne_zero)]
    exact congrArg (fun u ↦ f w.denom ^ M * aeval u (p i)) (RatFunc.num_div_denom w)
  have hwtrans := transcendental_iff_injective.mp hw.transcendental
  have hq (i : ι) : q i ≠ 0 := by
    intro h
    have he' := he i
    rw [h, map_zero] at he'
    exact (mul_ne_zero (pow_ne_zero _ (RatFunc.algebraMap_ne_zero w.denom_ne_zero))
      (fun hz ↦ hp i (hwtrans (hz.trans (map_zero _).symm)))) he'.symm
  have hEval := projectiveEval_substitution (K := K)
    (a := w.num) (b := w.denom) (n := M) (d := d)
  have hEval (u : Option K) (i : ι) := hEval (p i) ha hb u
  have hqr (a : K) : ∃ i, (q i).eval a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_binaryEval_ne_zero p hp hr (num_or_denom w (some a))
    refine ⟨i, ?_⟩
    change projectiveEval (M * d) (q i) (some a) ≠ 0
    rw [hEval]
    exact hi
  have hD : maxCoordinateDegree q = M * d := by
    unfold maxCoordinateDegree
    refine le_antisymm (Finset.sup_le fun i _ ↦ natDegree_binaryEval_le (p i) _ _ ha hb) ?_
    obtain ⟨i, hi⟩ := exists_binaryEval_ne_zero p hp hr (num_or_denom w none)
    have hc : (q i).coeff (M * d) ≠ 0 := by
      change projectiveEval (M * d) (q i) none ≠ 0
      rw [hEval]
      exact hi
    exact (le_natDegree_of_ne_zero hc).trans (degree_le_max q i)
  refine ⟨q, hq, hqr, hD.trans (Nat.mul_comm ..), he, ?_⟩
  ext P
  simp only [← RatFunc.aeval_X_left_eq_algebraMap, Set.mem_ofPred_eq,
    mem_marks_iff_projectiveRootSet RatFunc.X parameter_X_nonconstant RatFunc.adjoin_X q hq hqr]
  rw [value_eq_projectiveEval w hw P, mem_projectiveRootSet_iff_binaryEval p hp
    (num_or_denom w (P.value RatFunc.X))]
  change (∃ i, _) ↔ ∃ i, _
  refine exists_congr fun i ↦ ?_
  rw [← hEval (P.value RatFunc.X) i, ← hD]
  cases P.value RatFunc.X with
  | none =>
    simp only [Option.elim_none, projectiveEval]
    constructor
    · exact coeff_eq_zero_of_natDegree_lt
    · intro h
      exact lt_of_le_of_ne (degree_le_max q i) fun he ↦
        (leadingCoeff_ne_zero.mpr (hq i)) (by
          change (q i).coeff (maxCoordinateDegree q) = 0 at h
          rwa [← he, coeff_natDegree] at h)
  | some a => rfl

end AbcDConjecture.Plane.Descent
