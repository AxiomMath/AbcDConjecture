/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Riemann spaces of divisors

Sections are functions whose orders satisfy the bounds given by a divisor. Reducing one
coefficient by one imposes at most one linear condition, which gives finite dimensionality
and monotonicity of the degree minus the dimension.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four

open Filter Module
open scoped IntermediateField

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {D E : Divisor k F} {x y : F} {P : Place k F}

/-! ## Sections and order bounds -/

/-- A section is either zero or satisfies the order bound at every place. -/
theorem mem_space_iff : x ∈ space D ↔ x = 0 ∨ ∀ P, -D P ≤ P.ord x := .rfl

/-- Membership of a nonzero section is given by the coefficientwise order bounds. -/
theorem mem_space (hx : x ≠ 0) : x ∈ space D ↔ ∀ P, -D P ≤ P.ord x :=
  or_iff_right hx

/-- Enlarging the divisor enlarges its Riemann space. -/
theorem space_mono (h : D ≤ E) : space D ≤ space E := by
  intro x hx
  rw [mem_space_iff] at *
  exact hx.imp_right fun hx P ↦ (neg_le_neg (h P)).trans (hx P)

/-- The unit function is a section exactly for effective divisors. -/
@[simp] theorem one_mem_space : (1 : F) ∈ space D ↔ 0 ≤ D := by
  rw [mem_space one_ne_zero]
  simp only [Place.ord_one, neg_nonpos]
  rfl

/-- Reducing the coefficient at one place by one makes its order bound strict. -/
theorem mem_space_sub_single (hx : x ≠ 0) (hxD : x ∈ space D) :
    x ∈ space (D - Finsupp.single P 1) ↔ -D P < P.ord x := by
  rw [mem_space hx]
  refine ⟨fun h ↦ ?_, fun h Q ↦ ?_⟩
  · specialize h P
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h
    omega
  · rw [Finsupp.sub_apply]
    by_cases e : Q = P
    · subst Q
      rw [Finsupp.single_eq_same]
      omega
    rw [Finsupp.single_eq_of_ne e, sub_zero]
    exact (mem_space hx).mp hxD Q

/-- Multiplying sections gives a section of the sum of their divisors. -/
theorem mul_mem_space (hx : x ∈ space D) (hy : y ∈ space E) :
    x * y ∈ space (D + E) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
  refine (mem_space h).mpr fun P ↦ ?_
  rw [Finsupp.add_apply, neg_add, P.ord_mul hx' hy']
  exact add_le_add ((mem_space hx').mp hx P) ((mem_space hy').mp hy P)

section PrincipalDivisor

variable [FinitenessOfSupport.{u, v} k] [IsCurve k F]

/-- A nonzero function is a section when its principal divisor makes the divisor effective. -/
theorem mem_space_divs (hx : x ≠ 0) : x ∈ space D ↔ 0 ≤ divs x + D := by
  rw [mem_space hx, ← neg_le_iff_add_nonneg, Finsupp.le_def]
  simp only [Finsupp.neg_apply, divs_apply]

/-- For an effective divisor, the section condition bounds just the poles. -/
theorem mem_space_poles (h : 0 ≤ D) : x ∈ space D ↔ poles x ≤ D := by
  by_cases hx : x = 0
  · simp [hx, h]
  rw [mem_space_divs hx, poles_le_iff h, neg_le_iff_add_nonneg']

/-- The change in the section condition under adding a principal divisor is multiplication
by the corresponding function. -/
theorem mem_space_divs_add (hx : x ≠ 0) :
    y ∈ space (divs x + D) ↔ y * x ∈ space D := by
  by_cases hy : y = 0
  · simp [hy]
  rw [mem_space_divs hy, mem_space_divs (mul_ne_zero hy hx), divs_mul hy hx, add_assoc]

/-- A section with a single allowed pole and order exactly at the bound has that pole divisor. -/
theorem poles_single_of_ord {n : ℤ} (hn : 0 ≤ n)
    (hm : x ∈ space (Finsupp.single P n)) (hord : P.ord x = -n) :
    poles x = Finsupp.single P n := by
  refine le_antisymm ((mem_space_poles (Finsupp.single_nonneg.mpr hn)).mp hm)
    ((single_le_divisor (poles_nonneg x)).mpr ?_)
  rw [poles_apply, hord, neg_neg]
  exact le_max_left ..

end PrincipalDivisor

/-- The extra dimension allowed by raising a coefficient is spanned by one section, if
there is a section whose order attains the bound. -/
private theorem space_le_sub_single_sup_span [PlaceTheory.{u, v} k] [IsCurve k F]
    (D : Divisor k F) (P : Place k F) :
    ∃ y : F, y ≠ 0 ∧ space D ≤ space (D - Finsupp.single P 1) ⊔ Submodule.span k {y} := by
  by_cases hh : ∀ y ∈ space D, y ≠ 0 → -D P < P.ord y
  · refine ⟨1, one_ne_zero, le_trans ?_ le_sup_left⟩
    intro x hxD
    by_cases hx : x = 0
    · simp [hx]
    exact (mem_space_sub_single hx hxD).mpr (hh x hxD hx)
  push Not at hh
  obtain ⟨y, hyD, hy, hyP⟩ := hh
  have ey : P.ord y = -D P := le_antisymm hyP ((mem_space hy).mp hyD P)
  refine ⟨y, hy, fun x hxD ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hr : P.Reg (x / y) := by
    rw [P.reg_div_iff hx hy, ey]
    exact (mem_space hx).mp hxD P
  let a := P.res (x / y)
  let z := x - a • y
  refine Submodule.mem_sup.mpr
    ⟨z, ?_, a • y, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, sub_add_cancel ..⟩
  by_cases hz : z = 0
  · simp [hz]
  have hzD : z ∈ space D := (space D).sub_mem hxD ((space D).smul_mem a hyD)
  rw [mem_space_sub_single hz hzD]
  have hzdiv : P.Van (z / y) := by
    unfold z
    rw [sub_div, Algebra.smul_def, mul_div_cancel_right₀ _ hy]
    exact P.van_sub_res hr
  rwa [P.van_iff (div_ne_zero hz hy), P.ord_div hz hy, ey, sub_pos] at hzdiv

/-! ## Dimension of a Riemann space -/

section DivisorTheory

variable [DivisorTheory.{u, v} k] [IsCurve k F]

/-- The curve axiom supplies one function for which the degree formula gives a positive
pole degree, without requiring the ground field to be algebraically closed. -/
private theorem nonempty_place_of_divisorTheory : Nonempty (Place k F) := by
  obtain ⟨t, ht, hfin⟩ := IsCurve.exists_nonconstant_finite (k := k) (F := F)
  have hd : 0 < fdeg (k := k) t := by
    rw [ht.fdeg_eq]
    exact finrank_pos
  have h : 0 < deg (poles (k := k) t) := by
    rw [deg_poles]
    exact_mod_cast hd
  obtain ⟨P, -⟩ := exists_coeff_pos h
  exact ⟨P⟩

/-- Negative-degree divisors have no nonzero sections. -/
theorem space_bot_of_neg (h : deg D < 0) : space D = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [Submodule.mem_bot]
  by_contra hn
  have hdeg := deg_nonneg ((mem_space_divs hn).mp hx)
  rw [map_add, deg_divs, zero_add] at hdeg
  exact h.not_ge hdeg

/-- Riemann spaces are finite-dimensional even when the function field is not finite over
its ground field. -/
instance space_finite (D : Divisor k F) : Module.Finite k (space D) := by
  induction D using (measure (fun D : Divisor k F ↦ (deg D + 1).toNat)).wf.induction with
  | h D ih =>
    by_cases h : deg D < 0
    · rw [space_bot_of_neg h]
      infer_instance
    obtain ⟨P⟩ := nonempty_place_of_divisorTheory (k := k) (F := F)
    have := ih (D - Finsupp.single P 1) (by
      change (deg _ + 1).toNat < (deg _ + 1).toNat
      rw [map_sub, deg_single]
      omega)
    obtain ⟨y, -, hle⟩ := space_le_sub_single_sup_span D P
    exact Submodule.finiteDimensional_of_le hle

/-- Reducing a coefficient by one lowers dimension by at most one. -/
theorem ell_sub_single (D : Divisor k F) (P : Place k F) :
    ell D ≤ ell (D - Finsupp.single P 1) + 1 := by
  obtain ⟨y, hy, hle⟩ := space_le_sub_single_sup_span D P
  refine (Submodule.finrank_mono hle).trans ?_
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
    rw [finrank_span_singleton hy]
    exact le_rfl)

/-- A Riemann space has dimension zero exactly when it is the zero subspace. -/
theorem ell_zero_iff : ell D = 0 ↔ space D = ⊥ := Submodule.finrank_eq_zero

/-- A negative-degree divisor has Riemann space of dimension zero. -/
theorem ell_of_neg (h : deg D < 0) : ell D = 0 :=
  ell_zero_iff.mpr (space_bot_of_neg h)

/-- A Riemann space has positive dimension exactly when it contains a nonzero section. -/
theorem ell_pos_iff : 0 < ell D ↔ ∃ x ∈ space D, x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, Ne, ell_zero_iff, Submodule.eq_bot_iff]
  simp

/-- Positive dimension is equivalent to the existence of an effective representative by
adding a principal divisor of a nonzero function. -/
theorem ell_pos_iff_effective :
    0 < ell D ↔ ∃ x, x ≠ 0 ∧ 0 ≤ divs x + D := by
  rw [ell_pos_iff]
  refine exists_congr fun x ↦ ?_
  rw [and_comm]
  exact and_congr_right fun hx ↦ mem_space_divs hx

/-- The dimension drops when reducing a coefficient by one exactly when a nonzero section
attains that coefficient's order bound. -/
theorem ell_jump_iff :
    ell (D - Finsupp.single P 1) < ell D ↔
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  have hle := space_mono (D := D - Finsupp.single P 1)
    (E := D) (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one))
  constructor
  · intro hlt
    obtain ⟨x, hxD, hx⟩ :=
      IsConcreteLE.exists_of_lt (Submodule.lt_of_le_of_finrank_lt_finrank hle hlt)
    have hne : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
    rw [mem_space_sub_single hne hxD, not_lt] at hx
    exact ⟨x, hxD, hne, hx.antisymm ((mem_space hne).mp hxD P)⟩
  · rintro ⟨x, hxD, hne, hord⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge hle fun hge ↦
        ((mem_space_sub_single hne hxD).mp (hge hxD)).ne hord.symm)

/-- The degree minus the dimension is monotone in the divisor. -/
theorem deficiency_mono (h : D ≤ E) : deg D - ell D ≤ deg E - ell E := by
  obtain ⟨G, hG, rfl⟩ : ∃ G, 0 ≤ G ∧ E = D + G :=
    ⟨E - D, sub_nonneg.mpr h, (add_sub_cancel D E).symm⟩
  refine divisor_nonneg_induction
    (M := fun C ↦ deg D - ell D ≤ deg (D + C) - ell (D + C)) (by simp) ?_ G hG
  intro C _ ih P
  refine ih.trans ?_
  rw [← add_assoc, map_add deg (D + C), deg_single]
  have hdim := ell_sub_single (D + C + Finsupp.single P 1) P
  rw [add_sub_cancel_right] at hdim
  omega

/-- A divisor of nonnegative degree has at most its degree plus one independent sections. -/
theorem ell_le_deg (h : 0 ≤ deg D) : (ell D : ℤ) ≤ deg D + 1 := by
  obtain ⟨P⟩ := nonempty_place_of_divisorTheory (k := k) (F := F)
  let E := D - Finsupp.single P (deg D + 1)
  have he : deg E = -1 := by
    unfold E
    rw [map_sub, deg_single]
    omega
  have hle : E ≤ D := sub_le_self D (Finsupp.single_nonneg.mpr (by omega))
  have hdef := deficiency_mono hle
  rw [ell_of_neg (by omega), he] at hdef
  omega

/-- The zero divisor has a one-dimensional space of sections. -/
@[simp] theorem ell_zero : ell (0 : Divisor k F) = 1 := by
  have hpos : 0 < ell (0 : Divisor k F) := ell_pos_iff.mpr ⟨1, by simp, one_ne_zero⟩
  have hle := ell_le_deg (D := (0 : Divisor k F)) (by simp)
  rw [map_zero] at hle
  omega

/-- Adding a principal divisor does not change the dimension of a Riemann space. -/
theorem ell_divs_add (x : F) (D : Divisor k F) : ell (divs x + D) = ell D := by
  by_cases hx : x = 0
  · simp [hx]
  have hle (z : F) (hz : z ≠ 0) (E : Divisor k F) : ell (divs z + E) ≤ ell E := by
    let f : space (divs z + E) →ₗ[k] space E :=
      (LinearMap.mulRight k z).restrict fun _ hy ↦ (mem_space_divs_add (D := E) hz).mp hy
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      have hval := congrArg ((↑) : space E → F) hab
      change (a : F) * z = (b : F) * z at hval
      exact mul_right_cancel₀ hz hval
    exact LinearMap.finrank_le_finrank_of_injective hf
  refine le_antisymm (hle x hx D) ?_
  have hinv := hle x⁻¹ (inv_ne_zero hx) (divs x + D)
  rwa [divs_inv, neg_add_cancel_left] at hinv

end DivisorTheory

/-! ## Consequences of weak Riemann–Roch -/

variable [IsCurve k F] [RiemannRochBounds.{u, v} k]

/-- Divisors of degree at least the genus have an effective representative. -/
theorem exists_effective (h : (genus k F : ℤ) ≤ deg D) : ∃ x, x ≠ 0 ∧ 0 ≤ divs x + D :=
  ell_pos_iff_effective.mp (by have := rr_lower D; omega)

/-- In genus zero, the dimension is the degree plus one for divisors of nonnegative degree. -/
theorem ell_genus_zero (hg : genus k F = 0) (hD : 0 ≤ deg D) :
    (ell D : ℤ) = deg D + 1 := by
  have := ell_le_deg hD
  have := rr_lower D
  omega

/-- Every sufficiently high degree divisor has, for each place, a nonzero section attaining
its order bound there. -/
theorem section_high (F : Type v) [Field F] [Algebra k F] [IsCurve k F] :
    ∃ m : ℤ, ∀ D : Divisor k F, m ≤ deg D → ∀ P,
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  obtain ⟨m, hm⟩ := rr_high (k := k) F
  refine ⟨m + 1, fun D hD P ↦ ell_jump_iff.mp ?_⟩
  have hd := hm D (by omega)
  have he := hm (D - Finsupp.single P 1) (by rw [map_sub, deg_single]; omega)
  rw [map_sub, deg_single] at he
  omega

/-- All sufficiently large pole orders at a place can be realized with no other poles. -/
theorem Place.exists_poles_single (P : Place k F) :
    ∀ᶠ n : ℤ in atTop, ∃ x, poles x = Finsupp.single P n := by
  obtain ⟨m, hm⟩ := section_high (k := k) F
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (0 : ℤ)] with n hn h0
  obtain ⟨x, hx, -, ho⟩ := hm (Finsupp.single P n) (by rwa [deg_single]) P
  exact ⟨x, poles_single_of_ord h0 hx (by simpa using ho)⟩

end AbcDConjecture.Vojta.Unbounded.Four
