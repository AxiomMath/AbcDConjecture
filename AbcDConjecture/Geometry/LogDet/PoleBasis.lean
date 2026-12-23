/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.RingTheory.AlgebraTower

/-! # A polynomial basis adapted to the orders at infinity -/

open scoped BigOperators Polynomial

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four

noncomputable section

universe u v

private def previous {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (V : ℕ → Submodule k M) : ℕ → Submodule k M
  | 0 => ⊥
  | n + 1 => V n

section Places

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private abbrev poleIndex (t : F) := ↥(poles (k := k) t).support

private abbrev poleSpace (t : F) (n : ℕ) := space (n • poles (k := k) t)

variable {t : F} (hs : ∀ P : Place k F, poles (k := k) t P ≤ 1)

include hs

private theorem pole_coeff (P : poleIndex (k := k) t) : poles (k := k) t P = 1 := by
  have hne := Finsupp.mem_support_iff.mp P.property
  have hp : 0 ≤ poles (k := k) t P := poles_nonneg (k := k) t P
  have := hs P
  omega

variable [IsCurve k F] [RiemannRochBounds.{u, v} k]

private theorem simple_pole_order (P : poleIndex (k := k) t) : P.val.ord t = -1 := by
  have hp := pole_coeff hs P
  rw [poles_apply] at hp
  omega

omit hs [IsCurve k F] [RiemannRochBounds.{u, v} k] in
private theorem poleSpace_mono : Monotone (poleSpace (k := k) t) := by
  intro m n h
  exact space_mono (nsmul_le_nsmul_left (poles_nonneg _) h)

omit hs in
private theorem pow_mul_mem_poleSpace {x : F} {w : ℕ} (hx : x ∈ poleSpace (k := k) t w) (p : ℕ) :
    t ^ p * x ∈ poleSpace (k := k) t (p + w) := by
  have hp : t ^ p ∈ poleSpace (k := k) t p := by
    rw [poleSpace, mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow]
  simpa only [poleSpace, add_nsmul] using mul_mem_space hp hx

/-- Taking the residues of `x / t^n` is linear on the `n`th pole space. Extend these
maps to the ambient field so that they can be applied directly to finite sums. -/
private theorem exists_poleLead (ht : t ≠ 0) :
    ∃ L : ℕ → F →ₗ[k] (poleIndex (k := k) t → k),
      ∀ n x, x ∈ poleSpace (k := k) t n → ∀ P, L n x P = P.val.res (x / t ^ n) := by
  have hreg (n : ℕ) (x : poleSpace (k := k) t n) (P : poleIndex (k := k) t) :
      P.val.Reg ((x : F) * (t ^ n)⁻¹) := by
    by_cases hx : (x : F) = 0
    · simp [hx]
    rw [← div_eq_mul_inv, P.val.reg_div_iff hx (pow_ne_zero _ ht), P.val.ord_pow,
      simple_pole_order hs P]
    simpa [Finsupp.nsmul_apply, pole_coeff hs P] using (mem_space hx).mp x.property P
  let f (n : ℕ) : poleSpace (k := k) t n →ₗ[k] (poleIndex (k := k) t → k) :=
    LinearMap.pi fun P ↦ P.val.resHom.toLinearMap.comp
      (((LinearMap.mulRight k (t ^ n)⁻¹).comp (poleSpace (k := k) t n).subtype).codRestrict
        P.val.O.toSubmodule (fun x ↦ hreg n x P))
  choose L hL using fun n ↦ (f n).exists_extend
  refine ⟨L, fun n x hx P ↦ ?_⟩
  have h := LinearMap.congr_fun (hL n) ⟨x, hx⟩
  change L n x = f n ⟨x, hx⟩ at h
  rw [h]
  change P.val.res (x * (t ^ n)⁻¹) = _
  rw [div_eq_mul_inv]

private theorem mem_poleSpace_of_regular (x : F)
    (hx : ∀ P : Place k F, P.Reg t → P.Reg x) : x ∈ poleSpace (k := k) t (fdeg (k := k) x) := by
  rw [poleSpace, mem_space_poles (nsmul_nonneg (poles_nonneg _) _)]
  intro P
  by_cases hP : P ∈ (poles (k := k) t).support
  · have h := coeff_le_deg (poles_nonneg (k := k) x) P
    rw [deg_poles] at h
    simpa [Finsupp.nsmul_apply, pole_coeff hs ⟨P, hP⟩] using h
  · have hp : poles (k := k) t P = 0 := Finsupp.notMem_support_iff.mp hP
    have hr : P.Reg t := by
      rw [poles_apply, max_eq_right_iff, neg_nonpos] at hp
      exact hp
    simp [Finsupp.nsmul_apply, hp, poles_apply, hx P hr]

omit hs in
private theorem regular_of_mem_poleSpace {n : ℕ} {x : F} (hx : x ∈ poleSpace (k := k) t n)
    (P : Place k F) (hp : P.Reg t) : P.Reg x := by
  by_cases h : x = 0
  · simp [h]
  simpa [Finsupp.nsmul_apply, poles_apply, hp] using (mem_space h).mp hx P

/-- Vanishing of all leading coefficients lowers the pole bound by one. At level zero
it forces the section to vanish, since the resulting divisor has negative degree. -/
private theorem poleLead_eq_zero_iff (ht : t ≠ 0) (htdeg : 0 < deg (poles (k := k) t))
    (L : ℕ → F →ₗ[k] (poleIndex (k := k) t → k))
    (hL : ∀ n x, x ∈ poleSpace (k := k) t n → ∀ P, L n x P = P.val.res (x / t ^ n))
    {n : ℕ} {x : F} (hx : x ∈ poleSpace (k := k) t n) :
    L n x = 0 ↔ x ∈ previous (poleSpace (k := k) t) n := by
  by_cases h : x = 0
  · simp [h]
  have hreg (P : poleIndex (k := k) t) : P.val.Reg (x / t ^ n) := by
    rw [P.val.reg_div_iff h (pow_ne_zero _ ht), P.val.ord_pow, simple_pole_order hs P]
    simpa [Finsupp.nsmul_apply, pole_coeff hs P] using (mem_space h).mp hx P
  have hv : L n x = 0 ↔ ∀ P : poleIndex (k := k) t, -(n : ℤ) < P.val.ord x := by
    rw [funext_iff]
    apply forall_congr' fun P ↦ ?_
    rw [hL n x hx P, Pi.zero_apply, P.val.res_eq_zero_iff (hreg P),
      P.val.van_iff (div_ne_zero h (pow_ne_zero _ ht)), P.val.ord_div h (pow_ne_zero _ ht),
      P.val.ord_pow, simple_pole_order hs P, sub_pos]
    simp
  have he (P : Place k F) (hP : P ∉ (poles (k := k) t).support) : poles (k := k) t P = 0 :=
    Finsupp.notMem_support_iff.mp hP
  have haway (P : Place k F) (hP : P ∉ (poles (k := k) t).support) : P.Reg x := by
    simpa [Finsupp.nsmul_apply, he P hP] using (mem_space h).mp hx P
  rw [hv]
  cases n with
  | zero =>
      refine ⟨fun hp ↦ ?_, fun hx ↦ ?_⟩
      · have hdeg : deg (-poles (k := k) t) < 0 := by
          rw [map_neg]
          omega
        have hm : x ∈ space (-poles (k := k) t) := (mem_space h).mpr fun P ↦ by
          by_cases hP : P ∈ (poles (k := k) t).support
          · have hh := hp ⟨P, hP⟩
            change -(0 : ℤ) < P.ord x at hh
            simp only [Finsupp.neg_apply, neg_neg, pole_coeff hs ⟨P, hP⟩]
            omega
          · simpa [he P hP] using haway P hP
        rw [space_bot_of_neg hdeg] at hm
        exact hm
      · change x ∈ (⊥ : Submodule k F) at hx
        rw [Submodule.mem_bot] at hx
        exact (h hx).elim
  | succ n =>
      change (∀ P : poleIndex (k := k) t, -(↑(n + 1) : ℤ) < P.val.ord x) ↔
        x ∈ space (n • poles (k := k) t)
      rw [mem_space h]
      constructor
      · intro hp P
        by_cases hP : P ∈ (poles (k := k) t).support
        · have hh := hp ⟨P, hP⟩
          change -(↑(n + 1) : ℤ) < P.ord x at hh
          simp only [Finsupp.nsmul_apply, pole_coeff hs ⟨P, hP⟩, nsmul_eq_mul,
            mul_one]
          omega
        · simpa [Finsupp.nsmul_apply, he P hP] using haway P hP
      · intro hp P
        have hh := hp P
        simp only [Finsupp.nsmul_apply, pole_coeff hs P, nsmul_eq_mul, mul_one] at hh
        omega

end Places

section Filtration

variable {k M E : Type*} [Field k] [AddCommGroup M] [Module k M]
  [AddCommGroup E] [Module k E]

/-- Extend the leading-coefficient basis at each level, and give each basis vector
the first level at which it was chosen. -/
private theorem adapted_leading_basis [Module.Finite k E] (S : ℕ → Submodule k E)
    (hS : Monotone S) (m : ℕ) (hm : S m = ⊤) :
    ∃ (e : Module.Basis (Fin (Module.finrank k E)) k E)
      (w : Fin (Module.finrank k E) → ℕ),
      (∀ i, w i ≤ m) ∧
        ∀ n, Submodule.span k (e '' {i | w i ≤ n}) = S n := by
  classical
  let Bases (n : ℕ) := {s : Set E // LinearIndepOn k id s ∧ Submodule.span k s = S n}
  have hn0 : (∅ : Set E) ⊆ S 0 := Set.empty_subset _
  let B0 : Bases 0 :=
    ⟨(linearIndepOn_empty k id).extend hn0, (linearIndepOn_empty k id).linearIndepOn_extend hn0,
      ((linearIndepOn_empty k id).span_extend_eq_span hn0).trans (Submodule.span_eq _)⟩
  have hsub (n : ℕ) (s : Bases n) : s.val ⊆ S (n + 1) := by
    intro z hz
    apply hS (Nat.le_succ n)
    rw [← s.property.2]
    exact Submodule.subset_span hz
  let step (n : ℕ) (s : Bases n) : Bases (n + 1) :=
    ⟨s.property.1.extend (hsub n s), s.property.1.linearIndepOn_extend (hsub n s),
      (s.property.1.span_extend_eq_span (hsub n s)).trans (Submodule.span_eq _)⟩
  let B (n : ℕ) : Bases n := Nat.rec B0 step n
  have hB : Monotone (fun n ↦ (B n).val) := monotone_nat_of_le_succ fun n ↦
    (B n).property.1.subset_extend (hsub n (B n))
  let b : Module.Basis ((B m).val) k E := Module.Basis.mk (B m).property.1 (by
    simpa [← (B m).property.2] using hm.ge)
  let idx := b.indexEquiv (Module.finBasis k E)
  let e := b.reindex idx
  have he (i) : e i = (idx.symm i).val := by simp [e, b]
  have hfind (i) : ∃ n, (idx.symm i).val ∈ (B n).val := ⟨m, (idx.symm i).property⟩
  let w (i) := Nat.find (hfind i)
  have hw (i) : w i ≤ m := Nat.find_min' _ (idx.symm i).property
  have hweight (i n) : w i ≤ n ↔ (idx.symm i).val ∈ (B n).val :=
    ⟨fun h ↦ hB h (Nat.find_spec (hfind i)), fun h ↦ Nat.find_min' (hfind i) h⟩
  refine ⟨e, w, hw, fun n ↦ ?_⟩
  have hset : e '' {i | w i ≤ n} = (B (min n m)).val := by
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [he]
      exact (hweight i _).mp (le_min hi (hw i))
    · intro hz
      let z' : (B m).val := ⟨z, hB (min_le_right n m) hz⟩
      have hz' : (idx.symm (idx z')).val ∈ (B n).val := by
        rw [Equiv.symm_apply_apply]
        exact hB (min_le_left n m) hz
      exact ⟨idx z', (hweight _ _).mpr hz', by rw [he, Equiv.symm_apply_apply]⟩
  rw [hset, (B (min n m)).property.2]
  rcases le_total n m with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hm]
    exact (top_unique (hm ▸ hS h)).symm

private def level {ι : Type*} (w : ι → ℕ) (j : ℕ × ι) : ℕ := j.1 + w j.2

/-- Lift the leading coefficients and then generate the remainder at the previous level. -/
private theorem monomial_span {ι : Type*} (V : ℕ → Submodule k M) (hV : Monotone V)
    (L : ℕ → M →ₗ[k] E) (e : ι → E) (w : ι → ℕ) (u : ℕ × ι → M)
    (hmem : ∀ j, u j ∈ V (level w j))
    (hlead : ∀ n j, level w j = n → L n (u j) = e j.2)
    (hker : ∀ n x, x ∈ V n → (L n x = 0 ↔ x ∈ previous V n))
    (hspan : ∀ n, Submodule.span k (e '' {i | w i ≤ n}) = (V n).map (L n)) (n : ℕ) :
    Submodule.span k (u '' {j | level w j ≤ n}) = V n := by
  let U (n : ℕ) := Submodule.span k (u '' {j | level w j ≤ n})
  have hU : Monotone U := fun _ _ h ↦
    Submodule.span_mono (Set.image_mono fun _ hj ↦ le_trans hj h)
  have hUV (n) : U n ≤ V n := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hV hj (hmem j)
  have hlift (n) {x : M} (hx : x ∈ V n) : ∃ y ∈ U n, L n y = L n x := by
    have hle : (V n).map (L n) ≤ (U n).map (L n) := by
      rw [← hspan n]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, hi, rfl⟩
      have hj : level w (n - w i, i) = n := Nat.sub_add_cancel hi
      exact ⟨u (n - w i, i), Submodule.subset_span ⟨(n - w i, i), hj.le, rfl⟩, hlead n _ hj⟩
    exact hle ⟨x, hx, rfl⟩
  refine le_antisymm (hUV n) ?_
  have hstep (n) (hprev : previous V n ≤ U n) : V n ≤ U n := by
    intro x hx
    have ⟨y, hy, heq⟩ := hlift n hx
    have hd : x - y ∈ previous V n :=
      (hker n _ ((V n).sub_mem hx (hUV n hy))).mp (by rw [map_sub, heq, sub_self])
    rw [← sub_add_cancel x y]
    exact (U n).add_mem (hprev hd) hy
  induction n with
  | zero => exact hstep 0 bot_le
  | succ n ih => exact hstep (n + 1) (ih.trans (hU (Nat.le_succ n)))

/-- In any finite relation, the coefficients of highest weight vanish by independence
of the leading vectors. Induct on the weight bound. -/
private theorem monomial_independent {ι : Type*} (L : ℕ → M →ₗ[k] E) {e : ι → E}
    (he : LinearIndependent k e) (w : ι → ℕ) (u : ℕ × ι → M)
    (hlead : ∀ n j, level w j ≤ n → L n (u j) = if level w j = n then e j.2 else 0) :
    LinearIndependent k u := by
  classical
  have top_zero (n) (s : Finset (ℕ × ι)) (g : ℕ × ι → k)
      (hb : ∀ j ∈ s, level w j ≤ n) (h : ∑ j ∈ s, g j • u j = 0) :
      ∀ j ∈ s, level w j = n → g j = 0 := by
    let st := s.filter (fun j ↦ level w j = n)
    have hi : Function.Injective (fun j : ↥st ↦ j.val.2) := by
      intro a b hab
      change a.val.2 = b.val.2 at hab
      have ha := (Finset.mem_filter.mp a.property).2
      have hb' := (Finset.mem_filter.mp b.property).2
      change a.val.1 + w a.val.2 = n at ha
      change b.val.1 + w b.val.2 = n at hb'
      apply Subtype.ext
      refine Prod.ext ?_ hab
      rw [hab] at ha
      omega
    have hst : ∑ j ∈ st, g j • e j.2 = 0 := by
      have h' := congrArg (L n) h
      rw [map_sum, map_zero] at h'
      rw [show st = s.filter _ from rfl, Finset.sum_filter, ← h']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_smul, hlead n j (hb j hj)]
      split <;> simp_all
    have hlin := he.comp _ hi
    intro j hj hjn
    exact (Fintype.linearIndependent_iff.mp hlin (fun i : ↥st ↦ g i)
      ((Finset.sum_coe_sort st (fun j ↦ g j • e j.2)).trans hst))
      ⟨j, Finset.mem_filter.mpr ⟨hj, hjn⟩⟩
  rw [linearIndependent_iff']
  intro s g h
  have claim (n : ℕ) (s : Finset (ℕ × ι)) (hb : ∀ j ∈ s, level w j ≤ n)
      (h : ∑ j ∈ s, g j • u j = 0) : ∀ j ∈ s, g j = 0 := by
    induction n generalizing s with
    | zero => exact fun j hj ↦ top_zero 0 s g hb h j hj (Nat.eq_zero_of_le_zero (hb j hj))
    | succ n ih =>
        let s' := s.filter (fun j ↦ level w j ≤ n)
        have hd (j) (hj : j ∈ s) (hjn : ¬level w j ≤ n) : g j = 0 :=
          top_zero (n + 1) s g hb h j hj (by have := hb j hj; omega)
        have hs' : ∑ j ∈ s', g j • u j = 0 := by
          rw [Finset.sum_subset (Finset.filter_subset _ _) _ , h]
          intro j hj hj'
          rw [hd j hj (fun hp ↦ hj' (Finset.mem_filter.mpr ⟨hj, hp⟩)), zero_smul]
        intro j hj
        by_cases hjn : level w j ≤ n
        · exact ih s' (fun _ ha ↦ (Finset.mem_filter.mp ha).2) hs' j
            (Finset.mem_filter.mpr ⟨hj, hjn⟩)
        · exact hd j hj hjn
  exact claim (s.sup (level w)) s (fun _ hj ↦ Finset.le_sup hj) h

/-- At a level beyond all weights, the monomials above the `i`th basis vector contribute
exactly `m + 1 - w i` dimensions. -/
private theorem weighted_dimension {ι : Type*} [Fintype ι] (w : ι → ℕ) (u : ℕ × ι → M)
    (hu : LinearIndependent k u) (m : ℕ) (hw : ∀ i, w i ≤ m) :
    Module.finrank k (Submodule.span k (u '' {j | level w j ≤ m})) + (∑ i, w i) =
      Fintype.card ι * (m + 1) := by
  classical
  let I := Σ i : ι, Fin (m + 1 - w i)
  let j : I → ℕ × ι := fun a ↦ (a.2.val, a.1)
  have hj : Function.Injective j := by
    rintro ⟨i, ⟨p, hp⟩⟩ ⟨i', ⟨p', hp'⟩⟩ h
    obtain rfl : i = i' := congrArg Prod.snd h
    obtain rfl : p = p' := congrArg Prod.fst h
    rfl
  have hrange : Set.range (u ∘ j) = u '' {j | level w j ≤ m} := by
    ext z
    constructor
    · rintro ⟨⟨i, p⟩, rfl⟩
      refine ⟨(p, i), ?_, rfl⟩
      change p.val + w i ≤ m
      have := p.isLt
      omega
    · rintro ⟨⟨p, i⟩, hp, rfl⟩
      change p + w i ≤ m at hp
      exact ⟨⟨i, ⟨p, by omega⟩⟩, rfl⟩
  rw [← hrange, finrank_span_eq_card (hu.comp j hj)]
  change Fintype.card (Σ i : ι, Fin (m + 1 - w i)) + _ = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun i _ ↦ Nat.sub_add_cancel ((hw i).trans (Nat.le_succ m)))]
  simp

end Filtration

section CurveBasis

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  [IsCurve k F] [RiemannRochBounds.{u, v} k] [IsAlgClosed k]

omit [IsCurve k F] [RiemannRochBounds.{u, v} k] [IsAlgClosed k] in
private theorem poleIndex_card {t : F} (hs : ∀ P : Place k F, poles (k := k) t P ≤ 1) :
    Fintype.card (poleIndex (k := k) t) = fdeg (k := k) t := by
  classical
  have h : deg (poles (k := k) t) = ((poles (k := k) t).support.card : ℤ) := by
    rw [deg_apply, Finset.sum_congr rfl (fun P hP ↦ pole_coeff hs ⟨P, hP⟩)]
    simp
  rw [deg_poles] at h
  rw [Fintype.card_coe]
  exact_mod_cast h.symm

private theorem lifted_pole_basis (t : F) (hnc : Nonconstant k t)
    (hs : ∀ P : Place k F, poles (k := k) t P ≤ 1) :
    let N := fdeg (k := k) t
    ∃ (b : Fin N → F) (w : Fin N → ℕ),
      (∀ i, b i ∈ poleSpace (k := k) t (w i)) ∧
      (∀ n, Submodule.span k ((fun j : ℕ × Fin N ↦ t ^ j.1 * b j.2) ''
        {j | level w j ≤ n}) = poleSpace (k := k) t n) ∧
      LinearIndependent k (fun j : ℕ × Fin N ↦ t ^ j.1 * b j.2) ∧
      (∑ i, w i) + 1 = N + genus k F := by
  classical
  let N := fdeg (k := k) t
  let V := poleSpace (k := k) t
  let E := poleIndex (k := k) t → k
  have ht := hnc.ne_zero
  have hN : 0 < N := hnc.fdeg_pos
  have hdeg : 0 < deg (poles (k := k) t) := by rw [deg_poles]; exact_mod_cast hN
  have hE : Module.finrank k E = N := by
    change Module.finrank k (poleIndex (k := k) t → k) = N
    rw [Module.finrank_pi, poleIndex_card hs]
  obtain ⟨L, hL⟩ := exists_poleLead hs ht
  let S (n : ℕ) := (V n).map (L n)
  have hker (n x) (hx : x ∈ V n) : L n x = 0 ↔ x ∈ previous V n :=
    poleLead_eq_zero_iff hs ht hdeg L hL hx
  have hshift (p n : ℕ) (x : F) (hx : x ∈ V n) : L (p + n) (t ^ p * x) = L n x := by
    funext P
    rw [hL (p + n) _ (pow_mul_mem_poleSpace hx p), hL n x hx, pow_add,
      mul_div_mul_left _ _ (pow_ne_zero _ ht)]
  have hS : Monotone S := monotone_nat_of_le_succ fun n _ ⟨x, hx, heq⟩ ↦
    ⟨t ^ 1 * x, by simpa [Nat.add_comm 1 n] using pow_mul_mem_poleSpace hx 1, by
      simpa only [Nat.add_comm 1 n, heq] using hshift 1 n x hx⟩
  obtain ⟨d, hd⟩ := rr_high (k := k) F
  let r := d.toNat
  let m := r + 1
  have hdim (n : ℕ) (hn : r ≤ n) :
      (Module.finrank k (V n) : ℤ) = (n : ℤ) * N + 1 - genus k F := by
    have hd' : deg (n • poles (k := k) t) = (n : ℤ) * N := by
      rw [map_nsmul, deg_poles, nsmul_eq_mul]
    have hdn : d ≤ (n : ℤ) := by
      change d.toNat ≤ n at hn
      omega
    have hn' : n ≤ n * N := Nat.le_mul_of_pos_right _ hN
    simpa only [ell, hd'] using hd (n • poles (k := k) t)
      (by rw [hd']; exact hdn.trans (by exact_mod_cast hn'))
  have hSm : S m = ⊤ := by
    let f := (L m).comp (V m).subtype
    have hrange : f.range = S m := by
      ext y
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, x.property, hx⟩, fun ⟨x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy⟩⟩
    have hker' : f.ker = (V r).comap (V m).subtype := by
      ext x
      exact hker m x x.property
    have hrank := f.finrank_range_add_finrank_ker
    rw [hrange, hker', (Submodule.comapSubtypeEquivOfLe
      (poleSpace_mono (t := t) (k := k) (Nat.le_succ r))).finrank_eq] at hrank
    change Module.finrank k (S m) + Module.finrank k (V r) = Module.finrank k (V m) at hrank
    have hh := hdim m (Nat.le_succ r)
    have hh' := hdim r le_rfl
    rw [Submodule.eq_top_iff_finrank_eq, hE]
    have heq : ((m : ℕ) : ℤ) * N = (r : ℤ) * N + N := by
      simp [m, Nat.cast_add, add_mul]
    omega
  obtain ⟨e₀, w₀, hw₀, hspan₀⟩ := adapted_leading_basis S hS m hSm
  let e := e₀.reindex (finCongr hE)
  let w (i : Fin N) := w₀ ((finCongr hE).symm i)
  have hw (i : Fin N) : w i ≤ m := hw₀ _
  have hspan (n) : Submodule.span k (e '' {i | w i ≤ n}) = S n := by
    rw [← hspan₀ n]
    congr 1
    ext z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(finCongr hE).symm i, hi, by simp [e]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨finCongr hE i, by simpa [w] using hi, by simp [e]⟩
  have hex (i : Fin N) : ∃ b ∈ V (w i), L (w i) b = e i := by
    change e i ∈ S (w i)
    rw [← hspan]
    exact Submodule.subset_span ⟨i, show w i ≤ w i from le_rfl, rfl⟩
  choose b hb hbe using hex
  let U (j : ℕ × Fin N) := t ^ j.1 * b j.2
  have hmem (j) : U j ∈ V (level w j) := pow_mul_mem_poleSpace (hb j.2) j.1
  have htop (n j) (h : level w j = n) : L n (U j) = e j.2 := by
    rw [← h]
    exact (hshift j.1 (w j.2) (b j.2) (hb j.2)).trans (hbe j.2)
  have hslow (n j) (h : level w j < n) : L n (U j) = 0 := by
    cases n with
    | zero => omega
    | succ n =>
        exact (hker _ _ (poleSpace_mono h.le (hmem j))).mpr
          (poleSpace_mono (Nat.le_of_lt_succ h) (hmem j))
  have hv := monomial_span V poleSpace_mono L e w U hmem htop hker hspan
  have hli : LinearIndependent k U := monomial_independent L e.linearIndependent w U (by
    intro n j h
    by_cases he : level w j = n
    · rw [ite_eq_left he, htop n j he]
    · rw [ite_eq_right he, hslow n j (lt_of_le_of_ne h he)])
  refine ⟨b, w, hb, hv, hli, ?_⟩
  have hcount := weighted_dimension w U hli m hw
  rw [hv m, Fintype.card_fin, Nat.mul_succ] at hcount
  have h := hdim m (Nat.le_succ r)
  rw [Nat.mul_comm N m] at hcount
  have hc : (Module.finrank k (V m) : ℤ) + ((∑ i, w i : ℕ) : ℤ) = (m : ℤ) * N + N := by
    exact_mod_cast hcount
  change (∑ i, w i) + 1 = N + genus k F
  omega

end CurveBasis

/-- The polynomial linear-combination map sends the monomial basis of its domain to
the given `k`-basis, so it is also invertible over `k[X]`. -/
private theorem polynomial_basis_of_monomials {k A ι : Type*} [Field k] [AddCommGroup A]
    [Module k A] [Module k[X] A] [IsScalarTower k k[X] A] (b : ι → A)
    (hli : LinearIndependent k (fun j : ℕ × ι ↦ (Polynomial.X ^ j.1 : k[X]) • b j.2))
    (hsp : Submodule.span k (Set.range (fun j : ℕ × ι ↦ (Polynomial.X ^ j.1 : k[X]) • b j.2)) =
      ⊤) : ∃ B : Module.Basis ι k[X] A, ∀ i, B i = b i := by
  classical
  let b₀ := (Polynomial.basisMonomials k).smulTower
    (Finsupp.basisSingleOne : Module.Basis ι k[X] (ι →₀ k[X]))
  let b₁ := Module.Basis.mk hli hsp.ge
  let f := (Finsupp.linearCombination k[X] b).restrictScalars k
  let g := b₀.repr.trans b₁.repr.symm
  have hfg : f = g.toLinearMap := by
    apply b₀.ext
    intro j
    change f (b₀ j) = b₁.repr.symm (b₀.repr (b₀ j))
    rw [Module.Basis.repr_self, Module.Basis.repr_symm_single_one]
    simp [f, b₀, b₁, Module.Basis.smulTower_apply, Polynomial.coe_basisMonomials,
      Polynomial.monomial_one_right_eq_X_pow]
  have hfi : Function.Injective (Finsupp.linearCombination k[X] b) := by
    change Function.Injective f
    rw [hfg]
    exact g.injective
  have hfs : Function.Surjective (Finsupp.linearCombination k[X] b) := by
    change Function.Surjective f
    rw [hfg]
    exact g.surjective
  have hsp' : ⊤ ≤ Submodule.span k[X] (Set.range b) := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top.mpr hfs]
  exact ⟨Module.Basis.mk (linearIndependent_iff_injective_finsuppLinearCombination.mpr hfi) hsp',
    fun i ↦ Module.Basis.mk_apply _ _ _⟩

/-- In the affine chart for a parameter with reduced pole divisor, the integral basis can be
chosen with total pole weight `N+g-1`. -/
public theorem exists_pole_basis {k F : Type*}
    [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F]
    (t : F) (hnc : Nonconstant k t)
    (hs : ∀ P : Place k F, poles (k := k) t P ≤ 1) (A : Subalgebra k F)
    (hA : ∀ f, f ∈ A ↔ ∀ P : Place k F, P.Reg t → P.Reg f)
    [Algebra k[X] A] [IsScalarTower k k[X] A] (hX : ((algebraMap k[X] A .X : A) : F) = t) :
    let N := fdeg (k := k) t
    ∃ (b : Module.Basis (Fin N) k[X] A) (w : Fin N → ℕ),
      (∀ i, (b i : F) ∈ space ((w i) • poles (k := k) t)) ∧ (∑ i, w i) + 1 = N + genus k F := by
  classical
  let _ : DivisorTheory k := FunctionField.divisorTheory
  let _ : RiemannRochBounds k := FunctionField.weakRR
  let N := fdeg (k := k) t
  obtain ⟨b, w, hb, hv, hli, hw⟩ := lifted_pole_basis t hnc hs
  let bA (i : Fin N) : A := ⟨b i, (hA _).mpr (regular_of_mem_poleSpace (hb i))⟩
  let u (j : ℕ × Fin N) : A := (Polynomial.X ^ j.1 : k[X]) • bA j.2
  have hu (j : ℕ × Fin N) : (u j : F) = t ^ j.1 * b j.2 := by
    change (((Polynomial.X ^ j.1 : k[X]) • bA j.2 : A) : F) = _
    rw [Algebra.smul_def]
    change ((algebraMap k[X] A (Polynomial.X ^ j.1) : A) : F) * b j.2 = _
    rw [map_pow, Subalgebra.coe_pow, hX]
  have hui : LinearIndependent k u :=
    .of_comp A.val.toLinearMap (show LinearIndependent k (A.val.toLinearMap ∘ u) by
      change LinearIndependent k (fun j ↦ (u j : F))
      rw [funext hu]
      exact hli)
  have huA : Submodule.span k (Set.range u) = ⊤ := by
    apply top_unique
    intro x _
    have hx := mem_poleSpace_of_regular hs (x : F) ((hA _).mp x.property)
    have hle : poleSpace (k := k) t (fdeg (k := k) (x : F)) ≤
        (Submodule.span k (Set.range u)).map A.val.toLinearMap := by
      rw [← hv, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨j, _, rfl⟩
      exact ⟨u j, ⟨j, rfl⟩, hu j⟩
    obtain ⟨y, hy, heq⟩ := hle hx
    exact (Subtype.ext heq : y = x) ▸ hy
  obtain ⟨B, hB⟩ := polynomial_basis_of_monomials bA hui huA
  exact ⟨B, w, fun i ↦ hB i ▸ hb i, hw⟩

end

end AbcDConjecture.LogDet
