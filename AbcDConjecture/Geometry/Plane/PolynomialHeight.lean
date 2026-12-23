/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Identities.RootCount
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.Plane.Parameter
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.MarkCount
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs

/-! # Projective height and marked places in a rational parameter -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open scoped BigOperators IntermediateField

namespace AbcDConjecture.Plane

universe u v

/-- Multiplying all coordinates by the same nonzero function changes the line divisor by a
principal divisor, preserving its degree and the set of marked places. -/
theorem degree_marks_scale {K : Type u} {F : Type v} {ι : Type*}
    [Field K] [Field F] [Algebra K F] [IsCurve K F] [DivisorTheory.{u, v} K]
    [Finite ι] [Nonempty ι]
    (x : ι → F) (hx : ∀ i, x i ≠ 0) {c : F} (hc : c ≠ 0) :
    deg (lineDiv K (fun i ↦ c * x i)) = deg (lineDiv K x) ∧
      marks K (fun i ↦ c * x i) = marks K x := by
  constructor
  · have hD : lineDiv K (fun i ↦ c * x i) = lineDiv K x - divs c := by
      ext P
      rw [Finsupp.sub_apply, divs_apply]
      apply le_antisymm
      · obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv (fun i ↦ c * x i) P
        rw [← hi, P.ord_mul hc (hx i)]
        have := neg_ord_le_lineDiv x P i
        omega
      · obtain ⟨i, hi⟩ := exists_neg_ord_eq_lineDiv x P
        have h := neg_ord_le_lineDiv (fun i ↦ c * x i) P i
        rw [P.ord_mul hc (hx i)] at h
        omega
    rw [hD, map_sub, deg_divs, sub_zero]
  · ext P
    simp only [marks, Set.mem_ofPred_eq, P.ord_mul hc (hx _), ne_eq, add_right_inj]

/-- For a tuple of polynomials in a rational parameter without common roots, its height
is the maximum degree and its marked places count the distinct projective roots. -/
theorem polynomial_height {K F ι : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] [Nonempty ι]
    (t : F) (ht : Nonconstant K t) (hgen : K⟮t⟯ = ⊤) (x : ι → Polynomial K)
    (hn : ∀ i, x i ≠ 0) (hroot : ∀ a : K, ∃ i, (x i).eval a ≠ 0) :
    let y := fun i ↦ Polynomial.aeval t (x i)
    deg (lineDiv K y) = (maxCoordinateDegree x : ℤ) ∧
      (marks K y).ncard = geometricRootCount x := by
  classical
  intro y
  obtain ⟨_, hbij, hord⟩ := rational_parameter t ht hgen
  let e : Place K F ≃ Option K := Equiv.ofBijective (fun P ↦ P.value t) hbij
  let O := e.symm none
  have hO : O.value t = none := e.apply_symm_apply none
  have hnone (P : Place K F) (hP : P.value t = none) : P = O :=
    hbij.injective (hP.trans hO.symm)
  have hfinite (P : Place K F) (a : K) (hP : P.value t = some a) (i : ι) :
      P.ord (y i) = (x i).rootMultiplicity a := by
    simpa only [hP, Option.elim_some] using hord P (x i) (hn i)
  have hinfty (P : Place K F) (hP : P.value t = none) (i : ι) :
      P.ord (y i) = -((x i).natDegree : ℤ) := by
    simpa only [hP, Option.elim_none] using hord P (x i) (hn i)
  have hroot_ord (P : Place K F) (a : K) (hP : P.value t = some a) (i : ι) :
      P.ord (y i) ≠ 0 ↔ (x i).IsRoot a := by
    rw [hfinite P a hP i, ← Polynomial.rootMultiplicity_pos (hn i), Nat.pos_iff_ne_zero]
    simp
  have hzero (P : Place K F) (a : K) (hP : P.value t = some a) :
      ∃ i, P.ord (y i) = 0 := by
    obtain ⟨i, hi⟩ := hroot a
    exact ⟨i, not_not.mp (mt (hroot_ord P a hP i).mp hi)⟩
  let R : Finset K := (∏ i, x i).roots.toFinset
  have hR (a : K) : a ∈ R ↔ ∃ i, (x i).IsRoot a := by
    have hp : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hn i
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.isRoot_prod,
      Finset.mem_univ, true_and]
  let someEmb : K ↪ Option K := ⟨some, fun _ _ h ↦ Option.some.inj h⟩
  let S := R.map someEmb
  have hS (a : K) : some a ∈ S ↔ a ∈ R := Finset.mem_map' someEmb
  have hnoneS : none ∉ S := by
    intro h
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    change some a = none at ha
    nomatch ha
  let liftFinset (s : Finset (Option K)) := s.map e.symm.toEmbedding
  have hLift (s : Finset (Option K)) (P : Place K F) :
      P ∈ liftFinset s ↔ P.value t ∈ s := by
    change P ∈ s.map e.symm.toEmbedding ↔ e P ∈ s
    simpa only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using
      (Finset.mem_map' e.symm.toEmbedding (a := e P) (s := s))
  -- The orders of every coordinate are supported on the finite root set and infinity.
  have hdiv (i : ι) (P : Place K F) : divs (k := K) (y i) P = P.ord (y i) := by
    have hsupport (Q : Place K F) (hQ : Q.ord (y i) ≠ 0) :
        Q ∈ liftFinset (insert none S) := by
      rw [hLift]
      cases h : Q.value t with
      | none => exact Finset.mem_insert_self _ _
      | some a =>
        exact Finset.mem_insert_of_mem ((hS a).mpr ((hR a).mpr
          ⟨i, (hroot_ord Q a h i).mp hQ⟩))
    exact Classical.epsilon_spec
      (show ∃ D : Divisor K F, ∀ Q, D Q = Q.ord (y i) from
        ⟨Finsupp.onFinset _ _ hsupport, fun _ ↦ Finsupp.onFinset_apply⟩) P
  have hle (i : ι) : (x i).natDegree ≤ maxCoordinateDegree x := by
    unfold maxCoordinateDegree
    exact Finset.le_sup (f := fun j ↦ (x j).natDegree) (Finset.mem_univ i)
  obtain ⟨m, hm⟩ : ∃ m, maxCoordinateDegree x = (x m).natDegree := by
    rw [maxCoordinateDegree, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ (x i).natDegree)
    exact ⟨m, hm⟩
  constructor
  · let D : Divisor K F := Finsupp.single O (maxCoordinateDegree x : ℤ)
    have hDzero (P : Place K F) (a : K) (hP : P.value t = some a) : D P = 0 :=
      Finsupp.single_eq_of_ne' (fun h ↦ by rw [← h, hO] at hP; cases hP)
    have hD : lineDiv K y = D := by
      have hupper : lineDiv K y ≤ D := by
        unfold lineDiv
        apply Finset.sup'_le
        intro i _ P
        rw [Finsupp.neg_apply, hdiv]
        cases hP : P.value t with
        | none =>
          rw [hnone P hP, hinfty O hO, neg_neg]
          simpa [D] using hle i
        | some a =>
          rw [hfinite P a hP, hDzero P a hP]
          simp
      have hlower (i : ι) : -divs (k := K) (y i) ≤ lineDiv K y := by
        let := Fintype.ofFinite ι
        unfold lineDiv
        exact Finset.le_sup' (fun j ↦ -divs (k := K) (y j)) (Finset.mem_univ i)
      ext P
      refine le_antisymm (hupper P) ?_
      cases hP : P.value t with
      | none =>
        rw [hnone P hP]
        simpa [Finsupp.neg_apply, D, hdiv, hinfty O hO, hm] using hlower m O
      | some a =>
        obtain ⟨i, hi⟩ := hzero P a hP
        simpa [Finsupp.neg_apply, hDzero P a hP, hdiv, hi] using hlower i P
    simp [hD, D, deg]
  · let drop := ∃ i, (x i).natDegree < maxCoordinateDegree x
    have hmarks_fin (P : Place K F) (a : K) (hP : P.value t = some a) :
        P ∈ marks K y ↔ some a ∈ S := by
      obtain ⟨j, hj⟩ := hzero P a hP
      rw [hS, hR]
      constructor
      · rintro ⟨i, l, h⟩
        by_cases hi : P.ord (y i) = 0
        · exact ⟨l, (hroot_ord P a hP l).mp (fun hl ↦ h (hi.trans hl.symm))⟩
        · exact ⟨i, (hroot_ord P a hP i).mp hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, j, by simpa only [hj] using (hroot_ord P a hP i).mpr hi⟩
    have hmarks_inf (P : Place K F) (hP : P.value t = none) :
        P ∈ marks K y ↔ drop := by
      change (∃ i j, P.ord (y i) ≠ P.ord (y j)) ↔ drop
      simp only [hinfty P hP, ne_eq, neg_inj, Int.ofNat_inj]
      constructor
      · rintro ⟨i, j, h⟩
        by_cases hi : (x i).natDegree = maxCoordinateDegree x
        · exact ⟨j, lt_of_le_of_ne (hle j) (fun hj ↦ h (hi.trans hj.symm))⟩
        · exact ⟨i, lt_of_le_of_ne (hle i) hi⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, m, ne_of_lt (hm ▸ hi)⟩
    let T := if drop then insert none S else S
    have hmarks : marks K y = (liftFinset T : Set (Place K F)) := by
      ext P
      rw [Finset.mem_coe, hLift]
      cases hP : P.value t with
      | none => by_cases hd : drop <;> simp [hmarks_inf P hP, T, hd, hnoneS]
      | some a => by_cases hd : drop <;> simp [hmarks_fin P a hP, T, hd]
    -- The set of marks is exactly a finset transported along the parameter bijection.
    rw [hmarks, Set.ncard_coe_finset, Finset.card_map]
    unfold geometricRootCount
    change T.card = R.card + if drop then 1 else 0
    by_cases h : drop <;> simp [T, h, S, Finset.card_insert_of_notMem hnoneS]

end AbcDConjecture.Plane
