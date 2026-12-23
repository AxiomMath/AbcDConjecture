/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import AbcDConjecture.Vojta.Unbounded.ProjectiveRadical
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.EssentialFiniteness
import AbcDConjecture.Transcendence.Arith.AlgHeight.Operations
import AbcDConjecture.Transcendence.Fields.Core
import AbcDConjecture.Vojta.Geometry.Ultrafield.BoundedHeight
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.DivInvMonoid
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Image
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Filter.Basic

/-!
# Function fields of generic sequences

A generic sequence of normalized zero-sum tuples gives a finitely generated subfield of the
ultraproduct. Every element of the subfield has height bounded by a constant times the tuple
height along the ultrafilter.
-/

namespace AbcDConjecture.Vojta.Unbounded.HigherAbc

open Filter AbcDConjecture.Vojta.Geometry Ultrafield AbcDConjecture.Transcendence.Arith
  MvPolynomial IntermediateField

variable {m : ℕ}

/-- Adjoin the first `m` coordinates; the sum relation determines the last coordinate. -/
private lemma generated {U : Type} [Field U] [CharZero U]
    (t : Fin (m + 1) → U) (ht : ∑ j, t j = -1)
    (hai : AlgebraicIndependent ℚ (t ∘ Fin.castSucc))
    (cheap : Subfield U) (hcheap : ∀ j, t j ∈ cheap) :
    ∃ K : IntermediateField ℚ U,
      Algebra.EssFiniteType ℚ K ∧ K.toSubfield ≤ cheap ∧
      ∃ x : Fin (m + 1) → K,
        IsTranscendenceBasis ℚ (x ∘ Fin.castSucc) ∧
        ∑ j, x j = -1 ∧ ∀ j, (x j : U) = t j := by
  let K := adjoin ℚ (Set.range (t ∘ Fin.castSucc))
  refine ⟨K, essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range _)),
    adjoin_le_subfield _ _ ?_ ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact SubfieldClass.ratCast_mem cheap q
  · rintro _ ⟨j, rfl⟩
    exact hcheap _
  have hcast (j : Fin m) : t j.castSucc ∈ K := subset_adjoin _ _ ⟨j, rfl⟩
  have hmem (j) : t j ∈ K := by
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.sum_univ_castSucc] at ht
      rw [eq_sub_iff_add_eq'.mpr ht]
      exact sub_mem (neg_mem (one_mem K)) (sum_mem (fun i _ => hcast i))
    | cast j => exact hcast j
  let x (j) : K := ⟨t j, hmem j⟩
  have gen : adjoin ℚ (Set.range (x ∘ Fin.castSucc)) = ⊤ := by
    suffices h :
      letI : Algebra ℚ K := K.algebra'; adjoin ℚ (Set.range (x ∘ Fin.castSucc)) = ⊤ from h
    apply lift_injective K
    rw [IntermediateField.lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  refine ⟨x, tb_iff.mpr ⟨.of_comp K.val hai, ?_⟩, ?_, fun _ => rfl⟩
  · rw [gen]
    exact top_unique (le_acl _)
  · apply K.val.injective
    rw [map_sum, map_neg, map_one]
    exact ht

variable {ι : Type} (u : Ultrafilter ι) {E : ι → Type}
  [∀ i, Field (E i)] [∀ i, NumberField (E i)]

/-- Eventual nonvanishing of each polynomial gives algebraic independence in the ultraproduct. -/
private lemma ai {J : Type} (y : ∀ i, J → E i)
    (hdense : ∀ Q : MvPolynomial J ℚ, Q ≠ 0 → ∀ᶠ i in u, aeval (y i) Q ≠ 0) :
    AlgebraicIndependent ℚ (fun j => mk (u := u) (fun i => y i j)) := by
  let z j i := y i j
  rw [algebraicIndependent_iff]
  intro Q he
  let f : (∀ i, E i) →ₐ[ℚ] Ultrafield u E := mk.toRatAlgHom
  have h : f (aeval z Q) = 0 := by
    rw [comp_aeval_apply]
    exact he
  have hmk : mk (u := u) (aeval z Q) = 0 := h
  by_contra hQ
  obtain ⟨i, h, hne⟩ := ((mk_eq_zero.mp hmk).and (hdense Q hQ)).exists
  change Pi.evalAlgHom ℚ E i (aeval z Q) = 0 at h
  rw [comp_aeval_apply] at h
  exact hne h

/-- A generic sequence of normalized zero-sum tuples with height tending to infinity determines
an embedded function field. The first `m` coordinates after the leading `1` give a transcendence
basis. The height of each element's representative is eventually at most a constant times the
height of the tuples. -/
public lemma exists_function_field
    (a : ∀ i, Fin (m + 2) → E i)
    (hsum : ∀ i, ∑ j, a i j = 0) (hne : ∀ i j, a i j ≠ 0) (h1 : ∀ i, a i 0 = 1)
    (hlim : Tendsto (fun i => tupleHeight (a i)) u atTop)
    (hdense : ∀ Q : MvPolynomial (Fin m) ℚ, Q ≠ 0 →
      ∀ᶠ i in u, aeval (a i ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra.EssFiniteType ℚ K)
      (x : Fin (m + 1) → K) (φ : K →+* Ultrafield u E),
      IsTranscendenceBasis ℚ (x ∘ Fin.castSucc) ∧ (∀ j, x j ≠ 0) ∧
      ∑ j, x j = -1 ∧
      (∀ j, φ (x j) = mk (fun i => a i j.succ)) ∧
      ∀ z, ∃ C, ∀ᶠ i in u, NumberField.absLogHeight₁ ((φ z).rep i) ≤ C * tupleHeight (a i) := by
  let t (j : Fin (m + 1)) : Ultrafield u E := mk (fun i => a i j.succ)
  have ht : ∑ j, t j = -1 := by
    have h : ∑ j : Fin (m + 1), (fun i => a i j.succ) = -1 := by
      funext i
      specialize hsum i
      rw [Fin.sum_univ_succ, h1] at hsum
      rw [Finset.sum_apply]
      exact (neg_eq_of_add_eq_zero_right hsum).symm
    dsimp only [t]
    rw [← map_sum, h, map_neg, map_one]
  have cheap j : t j ∈ bddHeight hlim :=
    mk_mem_bddHeight.mpr ⟨1, .of_forall (fun i => by
      rw [one_mul, tupleHeight_eq, ← affineHeight_of_one ⟨0, h1 i⟩]
      exact height_le_affineHeight (Set.finite_range _) _)⟩
  obtain ⟨K, hfg, hb, x, htb, hx, hx'⟩ := generated t ht
    (ai u (fun i => a i ∘ Fin.succ ∘ Fin.castSucc) hdense) _ cheap
  refine ⟨K, inferInstance, inferInstance, hfg, x, K.val.toRingHom, htb, ?_, hx, hx',
    fun z => mem_bddHeight.mp (hb z.property)⟩
  intro j he
  have h : t j = 0 := by rw [← hx', he]; rfl
  exact mk_ne_zero.mpr (.of_forall (fun i => hne i j.succ)) h

end AbcDConjecture.Vojta.Unbounded.HigherAbc
