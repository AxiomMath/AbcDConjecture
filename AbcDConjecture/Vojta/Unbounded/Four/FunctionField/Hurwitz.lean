/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.AffineChart
import AbcDConjecture.ABC.Curve.Hurwitz.Filtration
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.RiemannSpace
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Fiber
import AbcDConjecture.ABC.Curve.Hurwitz.AffineBound
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # Generic fiber size and the Hurwitz lower bound

The pole-divisor filtration on an affine chart satisfies the hypotheses of the affine
Hurwitz bound. Comparison of the two notions of fiber gives simple generic fibers.
Moving a simple fiber to infinity then gives the bound for the original parameter.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

namespace FunctionField

universe u v

variable {k : Type u} [Field k]

open Module Filter

variable {F : Type v} [Field F] [Algebra k F] {x : F}

private theorem space_inf (D E : Divisor k F) :
    space (D ⊓ E) = space D ⊓ space E := by
  refine le_antisymm (le_inf (space_mono inf_le_left) (space_mono inf_le_right))
    (fun z ⟨h, h'⟩ ↦ ?_)
  by_cases hz : z = 0
  · simp [hz]
  refine (mem_space hz).mpr (fun P ↦ ?_)
  rw [Finsupp.inf_apply]
  have := (mem_space hz).mp h P
  have := (mem_space hz).mp h' P
  omega

variable [IsCurve k F] [RiemannRochBounds.{u, v} k]

private theorem space_sup_high (F : Type v) [Field F] [Algebra k F] [IsCurve k F] :
    ∃ n : ℤ, ∀ D E : Divisor k F, n ≤ deg (D ⊓ E) →
      space D ⊔ space E = space (D ⊔ E) := by
  obtain ⟨n, h⟩ := rr_high (k := k) F
  unfold ell at h
  refine ⟨n, fun D E hn ↦
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (space_mono le_sup_left) (space_mono le_sup_right)) ?_⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (space D) (space E)
  rw [← space_inf] at eq
  have hd := congrArg deg (inf_add_sup D E)
  rw [map_add, map_add] at hd
  have := h _ hn
  have := h D (hn.trans (deg_mono inf_le_left))
  have := h E (hn.trans (deg_mono inf_le_right))
  have := h (D ⊔ E) (hn.trans (deg_mono (le_trans inf_le_left le_sup_left)))
  omega

variable [IsAlgClosed k]

private theorem high (hx : Nonconstant k x) (n : ℤ) :
    ∀ᶠ d : ℕ in atTop, n ≤ deg (d • poles (k := k) x) := by
  filter_upwards [eventually_ge_atTop n.toNat] with d hd
  rw [map_nsmul, deg_poles, nsmul_eq_mul]
  exact le_trans (show n ≤ (d : ℤ) by omega)
    (by exact_mod_cast Nat.le_mul_of_pos_right d hx.fdeg_pos)

private theorem generate (hx : Nonconstant k x) :
    ∀ᶠ d : ℕ in atTop, ∀ w ∈ space ((d + 1) • poles (k := k) x),
      ∃ y ∈ space (d • poles (k := k) x), ∃ z ∈ space (d • poles (k := k) x), w = y + x * z := by
  let E := divs (k := k) x⁻¹
  obtain ⟨n, h⟩ := space_sup_high (k := k) F
  filter_upwards [high hx (n - deg (0 ⊓ E))] with d hd w hw
  let D := d • poles (k := k) x
  have hi : D ⊓ (E + D) = (0 ⊓ E) + D := by rw [inf_add, zero_add]
  have hs : D ⊔ (E + D) = (d + 1) • poles (k := k) x := by
    rw [add_comm d, add_smul, one_smul]
    change _ = (-divs (k := k) x ⊔ 0) + D
    rw [sup_add, zero_add, sup_comm D, ← divs_inv]
  have hn : n ≤ deg (D ⊓ (E + D)) := by
    rw [hi, map_add, ← sub_le_iff_le_add']
    exact hd
  rw [← hs, ← h _ _ hn] at hw
  obtain ⟨y, hy, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
  exact ⟨y, hy, u * x⁻¹, (mem_space_divs_add (inv_ne_zero hx.ne_zero)).mp hu,
    by rw [mul_left_comm x, mul_inv_cancel₀ hx.ne_zero, mul_one]⟩

section Chart

open Polynomial

omit [RiemannRochBounds.{u, v} k] in
private theorem slim {A : Type*} [CommRing A] [IsDedekindDomain A] (nf : ¬ IsField A) :
    ABC.Curve.Hurwitz.HasCyclicCotangentSpaces A := by
  intro m hm
  have h : m ^ 2 ≠ 0 := pow_ne_zero _ (Ring.ne_bot_of_isMaximal_of_not_isField hm nf)
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.pow_le_self (by decide)) h
  refine ⟨z, ?_, by rw [sup_comm, hz]⟩
  rw [← hz]
  exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))

private def filtration (A : Subalgebra k F) (x : F) (d : ℕ) : Submodule k A :=
  (space (d • poles (k := k) x)).comap A.toSubmodule.subtype

variable {A : Subalgebra k F} [IsDedekindDomain A] [IsFractionRing A F]

omit [IsAlgClosed k] in
private theorem space_le (ha : Chart x A) (d : ℕ) :
    space (d • poles (k := k) x) ≤ A.toSubmodule := by
  intro y hy
  rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _)] at hy
  apply ha.mem_of_reg
  intro P hp
  rw [← poles_apply_eq_zero]
  exact le_antisymm ((hy P).trans (by simp [poles_apply_eq_zero.mpr hp])) (poles_nonneg y P)

private def filtrationEquiv (ha : Chart x A) (d : ℕ) :
    filtration A x d ≃ₗ[k] space (d • poles (k := k) x) :=
  Submodule.comapSubtypeEquivOfLe (space_le ha d)

private theorem good (hx : Nonconstant k x) (ha : Chart x A) [Algebra k[X] A]
    (ht : (ABC.Curve.Hurwitz.parameter k A : F) = x) :
    ABC.Curve.Hurwitz.DegreeFiltration (filtration A x) (fdeg (k := k) x) (genus k F) where
  positive := hx.fdeg_pos
  mono := fun _ _ hij ↦ Submodule.comap_mono
    (space_mono (nsmul_le_nsmul_left (poles_nonneg _) hij))
  finite d := Module.Finite.equiv (filtrationEquiv ha d).symm
  exhaustive y := by
    let z : F := y
    refine ⟨fdeg (k := k) z, (mem_space_poles (nsmul_nonneg (poles_nonneg _) _)).mpr ?_⟩
    change poles (k := k) z ≤ _
    intro P
    rw [Finsupp.smul_apply]
    rcases (show (0 : ℤ) ≤ poles (k := k) x P from poles_nonneg x P).eq_or_lt with h | h
    · have hp : P.Reg z := ha.le_O (poles_apply_eq_zero.mp h.symm) y.property
      rw [← h, smul_zero, poles_apply_eq_zero.mpr hp]
    · refine (coeff_le_deg (poles_nonneg z) P).trans ?_
      rw [deg_poles, nsmul_eq_mul]
      exact le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
  one := one_mem_space.mpr (nsmul_nonneg (poles_nonneg _) _)
  mul {y z i j} hy hz := by
    change (y : F) * z ∈ space _
    rw [add_smul]
    exact mul_mem_space hy hz
  variable_mem := by
    change (ABC.Curve.Hurwitz.parameter k A : F) ∈ space _
    rw [ht, one_smul, mem_space_poles (poles_nonneg _)]
  hilbert := by
    obtain ⟨n, h⟩ := rr_high (k := k) F
    filter_upwards [high hx n] with d hd
    have he := h _ hd
    rw [map_nsmul, deg_poles, nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ell] at he
    rw [(filtrationEquiv ha d).finrank_eq]
    omega
  generation := by
    filter_upwards [generate hx] with d hd w hw
    obtain ⟨y, hy, z, hz, e⟩ := hd w hw
    refine ⟨⟨y, space_le ha d hy⟩, hy, ⟨z, space_le ha d hz⟩, hz, Subtype.ext ?_⟩
    change (w : F) = y + (_ : F) * z
    rwa [ht]

omit [IsDedekindDomain A] [IsFractionRing A F] in
private theorem reduced (hx : Nonconstant k x)
    (full : (fiber (k := k) x none).ncard = fdeg (k := k) x) :
    ABC.Curve.Hurwitz.ReducedTop (filtration A x) (fdeg (k := k) x) := by
  refine Eventually.of_forall (fun d y _ hpow ↦ ?_)
  let n := fdeg (k := k) x
  have hn : 0 < n := hx.fdeg_pos
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  change (y : F) ^ n ∈ space (((d + 1) * n - 1) • poles (k := k) x) at hpow
  rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow] at hpow
  refine (mem_space_poles (nsmul_nonneg (poles_nonneg _) _)).mpr ?_
  change poles (k := k) (y : F) ≤ _
  intro P
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  have hlo : (0 : ℤ) ≤ poles (k := k) x P := poles_nonneg x P
  have hhi : poles (k := k) x P ≤ 1 := (hx.ncard_fiber_eq_iff none).mp full P
  have h := hpow P
  rw [Finsupp.smul_apply, Finsupp.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at h
  rcases (show poles (k := k) x P = 0 ∨ poles (k := k) x P = 1 by omega) with e | e
  · rw [e, mul_zero] at h ⊢
    exact nonpos_of_mul_nonpos_right h hn'
  · rw [e, mul_one] at h ⊢
    have hlt : (n : ℤ) * poles (k := k) (y : F) P < (n : ℤ) * (d + 1) := by
      apply h.trans_lt
      rw [mul_comm (n : ℤ), ← Nat.cast_succ, ← Nat.cast_mul, Nat.cast_lt]
      exact Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) hn) (by decide)
    exact Int.lt_add_one_iff.mp ((mul_lt_mul_iff_right₀ hn').mp hlt)

variable [CharZero k]

private theorem fibers (ha : Chart x A) [Algebra k[X] A]
    (ht : (ABC.Curve.Hurwitz.parameter k A : F) = x) (a : k) :
    (ABC.Curve.Hurwitz.fiber A a).ncard = (fiber x (some a)).ncard := by
  have reg (p : fiber x (some a)) : p.1.Reg x :=
    (p.1.value_eq_some_iff.mp p.property).1
  let g (p : fiber x (some a)) : ABC.Curve.Hurwitz.fiber A a :=
    ⟨p.1.resHom.comp (Subalgebra.inclusion (ha.le_O (reg p))), by
      change p.1.res (ABC.Curve.Hurwitz.parameter k A) = a
      rw [ht]
      exact (p.1.value_eq_some_iff.mp p.property).2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p q e
      exact Subtype.ext (ha.inj (reg p) (reg q) (fun y ↦
        congrArg (fun f : ABC.Curve.Hurwitz.fiber A a ↦ f.val y) e))
    rintro ⟨f, hf⟩
    obtain ⟨P, hp, he⟩ := ha.of_hom f
    have hm : P.value x = some a := by
      refine P.value_eq_some_iff.mpr ⟨hp, ?_⟩
      rw [← ht, he]
      exact hf
    exact ⟨⟨P, hm⟩, Subtype.ext (AlgHom.ext he)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

end Chart

variable [CharZero k]

private theorem affine_hurwitz (hx : Nonconstant k x) :
    (∀ᶠ a : k in cofinite, (fiber x (some a)).ncard = fdeg (k := k) x) ∧
    ((fiber (k := k) x none).ncard = fdeg (k := k) x →
      ∃ s : Finset k, 2 * (fdeg (k := k) x : ℤ) + 2 * (genus k F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg (k := k) x : ℤ) - ((fiber x (some a)).ncard : ℤ))) := by
  obtain ⟨_, _, _, _, A, _, _, _, _, ha, _, _, _, ht⟩ := chart_full hx
  obtain ⟨sizes, bound⟩ := ABC.Curve.Hurwitz.affine_hurwitz_bound
    (slim ha.not_field) (good hx ha ht)
  constructor
  · simpa only [fibers ha ht] using sizes.generic
  intro full
  obtain ⟨s, hs⟩ := bound (reduced hx full)
  simp only [fibers ha ht] at hs
  have h2 : 2 ≤ 2 * fdeg (k := k) x + 2 * genus k F := by have := hx.fdeg_pos; omega
  have hi := Int.ofNat_le.mpr hs
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum] at hi
  exact ⟨s, hi.trans (Finset.sum_le_sum (fun a _ ↦ (Nat.cast_sub (hx.ncard_fiber_le (some a))).le))⟩

/-! Moving infinity -/

omit [IsAlgClosed k] [CharZero k] in
private theorem eq_inv_value {P Q : Place k F} (hx : x ≠ 0) (h : P.value x = Q.value x) :
    P.value x⁻¹ = Q.value x⁻¹ := by
  classical
  have hr (p : Place k F) : p.res x = (p.value x).getD 0 := by
    by_cases hp : 0 ≤ p.ord x
    · rw [p.value_eq_some hp]; rfl
    rw [p.res_eq_zero_of_not_reg hp, p.value_eq_none_iff.mpr (not_le.mp hp)]
    rfl
  have hn (p : Place k F) : 0 ≤ p.ord x⁻¹ ↔ p.value x ≠ some 0 := by
    rw [p.ord_inv, neg_nonneg, Ne, p.value_eq_iff_van, map_zero, sub_zero, p.van_iff hx, not_lt]
  simp only [Place.value]
  rw [P.res_inv, Q.res_inv, hr P, hr Q]
  simp only [hn P, hn Q, h]

omit [IsAlgClosed k] [CharZero k] in
private theorem eq_move {P Q : Place k F} (hx : Nonconstant k x)
    (h : P.value x = Q.value x) (a : k) :
    P.value (x - algebraMap k F a)⁻¹ = Q.value (x - algebraMap k F a)⁻¹ := by
  apply eq_inv_value (hx.sub_algebraMap a).ne_zero
  open Polynomial in
    have e : 0 < (X - C a).natDegree := by simp
    have hp := P.value_aeval x e
    have hq := Q.value_aeval x e
    rw [map_sub, aeval_X, aeval_C] at hp hq
    rw [hp, hq, h]

/-- Moving a simple finite fiber to infinity preserves the degree and gives exactly that many
places at infinity. In particular every pole of the new parameter is simple. -/
public theorem exists_simple_pole_fiber (hx : Nonconstant k x) :
    ∃ a : k, let y := (x - algebraMap k F a)⁻¹
      fdeg (k := k) y = fdeg (k := k) x ∧ (fiber (k := k) y none).ncard = fdeg (k := k) y := by
  obtain ⟨a, ha⟩ := (affine_hurwitz hx).1.exists
  let y := (x - algebraMap k F a)⁻¹
  have hy : Nonconstant k y := (hx.sub_algebraMap a).inv
  have hd : fdeg (k := k) y = fdeg (k := k) x := by
    unfold y
    rw [fdeg_inv, fdeg, poles_sub_C]
    rfl
  have full : (fiber (k := k) y none).ncard = fdeg (k := k) y := by
    rw [← hy.fiberDiv_support, hd, ← ha, ← hx.fiberDiv_support]
    rfl
  exact ⟨a, hd, full⟩

private theorem hurwitz (hx : Nonconstant k x) :
    ∃ s : Finset (Option k),
      2 * (fdeg (k := k) x : ℤ) + 2 * (genus k F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg (k := k) x : ℤ) - ((fiber x a).ncard : ℤ)) := by
  obtain ⟨a, hd, full⟩ := exists_simple_pole_fiber hx
  let y := (x - algebraMap k F a)⁻¹
  have hy : Nonconstant k y := (hx.sub_algebraMap a).inv
  change fdeg (k := k) y = _ at hd
  change (fiber (k := k) y none).ncard = fdeg (k := k) y at full
  obtain ⟨s, hs⟩ := (affine_hurwitz hy).2 full
  rw [hd] at hs
  -- Each fiber of `y` contains a fiber of `x`.
  choose p hp using fun b : k ↦ hy.exists_value (some b)
  let f : k ↪ Option k := ⟨fun b ↦ (p b).value x, fun b c e ↦ by
    have : (p b).value y = (p c).value y := eq_move hx e a
    rw [hp, hp] at this
    exact Option.some.inj this⟩
  refine ⟨s.map f, hs.trans ?_⟩
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [sub_le_sub_iff_left, Int.ofNat_le]
  have sub : fiber x (f b) ⊆ fiber y (some b) :=
    fun P h ↦ (show P.value y = (p b).value y from eq_move hx h a).trans (hp b)
  exact Set.ncard_le_ncard sub (hy.finite_fiber _)

/-- Weak Riemann–Roch and the affine Hurwitz theorem imply geometric fiber theory. -/
public theorem finish : FunctionFieldTheory.{u, v} k where
  toRiemannRochBounds := inferInstance
  generic_fiber hx := (affine_hurwitz hx).1
  hurwitz hx := hurwitz hx

end FunctionField

end AbcDConjecture.Vojta.Unbounded.Four
