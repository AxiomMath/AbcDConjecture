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
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import AbcDConjecture.Arithmetic.PrimitiveScaling
import AbcDConjecture.Arithmetic.ProjectiveLifts
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic.FinCases

/-! # Remark 8.4: Alpöge's announced height bound for four `N`-th powers -/

public section

namespace AbcDConjecture.Remarks

/-- The height bound of Remark 8.4 for a bounding function `B`: every point over a number field
`K` on `c₁x₁^N + c₂x₂^N + c₃x₃^N + c₄x₄^N = 0`, for nonzero coefficients `cᵢ ∈ K`, `N ≥ 7` and
`N ≠ 8`, at which no two of the four terms cancel, has height at most
`B (degree of K, discriminant of K, ⌈height of (c₁, c₂, c₃, c₄)⌉)`. The height is Mathlib's
multiplicative height relative to `K`. The bound does not depend on `N`. -/
@[expose] def AlpogeHeightBound (B : ℕ × ℤ × ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : Fin 4 → K), (∀ i, c i ≠ 0) →
    ∀ N : ℕ, 7 ≤ N → N ≠ 8 → ∀ x : Fin 4 → K, (∑ i, c i * x i ^ N) = 0 →
      (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) →
      Height.mulHeight x ≤ B (Module.finrank ℚ K, NumberField.discr K, ⌈Height.mulHeight c⌉₊)

/-- Alpöge's announced explicit bound, uniform in `N`, as used in Remark 8.4. We render
"explicit" as a computable bounding function of the degree and discriminant of the number field
and of the height of the coefficient vector. -/
@[expose] def AlpogeFourTermHeightBound : Prop :=
  ∃ B : ℕ × ℤ × ℕ → ℕ, Computable B ∧ AlpogeHeightBound B

/-- Every rational projective point has a primitive integral representative. -/
private theorem exists_primitive_lift (p : Projectivization ℚ (Fin 4 → ℚ)) :
    ∃ (x : Fin 4 → ℤ) (hx : ((↑) : ℤ → ℚ) ∘ x ≠ 0), Finset.univ.gcd x = 1 ∧
      Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ x) hx = p := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) p.rep
  choose y hy using hb
  have hb0 : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  have hycast (i : Fin 4) : (y i : ℚ) = (b : ℤ) * p.rep i := by
    simpa [zsmul_eq_mul] using hy i
  have hy0 : y ≠ 0 := by
    intro h
    apply p.rep_nonzero
    funext i
    have := hycast i
    rw [h, Pi.zero_apply, Int.cast_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_left hb0
  obtain ⟨g, x, hg, hyx, hgcd⟩ := Arithmetic.exists_primitive_scaling y hy0
  have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hxi (i : Fin 4) : (x i : ℚ) = ((b : ℤ) / g) * p.rep i := by
    rw [div_mul_eq_mul_div, ← hycast i, hyx i, Int.cast_mul, mul_div_cancel_left₀ _ hg0]
  have hx : ((↑) : ℤ → ℚ) ∘ x ≠ 0 := by
    intro h
    apply p.rep_nonzero
    funext i
    have := hxi i
    rw [show (x i : ℚ) = 0 from congrFun h i, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (div_ne_zero hb0 hg0)
  refine ⟨x, hx, hgcd, ?_⟩
  conv_rhs => rw [← p.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨(b : ℤ) / g, funext fun i ↦ (hxi i).symm⟩

/-- Rational projective points of bounded height are finite in number. -/
private theorem finite_mulHeight_le (B : ℝ) :
    {p : Projectivization ℚ (Fin 4 → ℚ) | Projectivization.mulHeight p ≤ B}.Finite := by
  have hbox := Set.Finite.pi' (t := fun _ : Fin 4 ↦ Set.Icc (-⌈B⌉) ⌈B⌉)
    (fun _ ↦ Set.finite_Icc _ _)
  refine (hbox.biUnion fun x _ ↦ Set.Subsingleton.finite
    (s := {p | ∃ hx, Projectivization.mk ℚ (((↑) : ℤ → ℚ) ∘ x) hx = p}) ?_).subset ?_
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
    rfl
  · intro p hp
    obtain ⟨x, hx, hgcd, rfl⟩ := exists_primitive_lift p
    simp only [Set.mem_iUnion]
    refine ⟨x, fun i ↦ ?_, hx, rfl⟩
    have hheight : ((⨆ j, |x j| : ℤ) : ℝ) ≤ B := by
      have h : Projectivization.mulHeight (Projectivization.mk ℚ _ hx) ≤ B := hp
      rw [Projectivization.mulHeight_mk] at h
      exact (Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd).ge.trans h
    have hi : (|x i| : ℤ) ≤ ⌈B⌉ := Int.cast_le.mp <|
      (Int.cast_le.mpr (Finite.le_ciSup (fun j ↦ |x j|) i)).trans (hheight.trans (Int.le_ceil B))
    exact abs_le.mp hi

/-- Remark 8.4: Alpöge's announced bound gives the conclusion of Proposition 8.1 for every
`k ≥ 7` with `k ≠ 8`. -/
theorem finite_nondiagonal_signedFermatPoints_of_alpoge (hA : AlpogeFourTermHeightBound)
    (k : ℕ) (hk : 7 ≤ k) (hk8 : k ≠ 8) (e : Fin 4 → ℤˣ) :
    {p : Projectivization ℚ (Fin 4 → ℚ) |
      ∃ (x : Fin 4 → ℚ) (hx : x ≠ 0), Projectivization.mk ℚ x hx = p ∧
        let u : Fin 4 → ℚ := fun i ↦ ((e i : ℤ) : ℚ) * x i ^ k
        (∑ i, u i) = 0 ∧ ∀ i j, i ≠ j → u i + u j ≠ 0}.Finite := by
  obtain ⟨B, -, hB⟩ := hA
  let c : Fin 4 → ℚ := fun i ↦ ((e i : ℤ) : ℚ)
  refine (finite_mulHeight_le
    (B (Module.finrank ℚ ℚ, NumberField.discr ℚ, ⌈Height.mulHeight c⌉₊))).subset ?_
  rintro _ ⟨x, hx, rfl, hsum, hno⟩
  change Projectivization.mulHeight (Projectivization.mk ℚ x hx) ≤ _
  rw [Projectivization.mulHeight_mk]
  exact hB ℚ c (fun i ↦ by simp [c]) k hk hk8 x hsum hno

/-- The coefficient vector `(1, 1, ±1, -1)` of Theorem 8.1 has height one. -/
private theorem ceil_mulHeight_signs (e : ℤˣ) :
    ⌈Height.mulHeight (((↑) : ℤ → ℚ) ∘ ![1, 1, (e : ℤ), -1])⌉₊ = 1 := by
  have hg : Finset.univ.gcd ![(1 : ℤ), 1, (e : ℤ), -1] = 1 :=
    Int.eq_one_of_dvd_one Finset.Int.finsetGcd_nonneg
      (Finset.gcd_dvd (Finset.mem_univ (0 : Fin 4)))
  have habs : (fun i ↦ |![(1 : ℤ), 1, (e : ℤ), -1] i|) = fun _ ↦ 1 := by
    funext i
    fin_cases i <;> simp [Int.abs_eq_natAbs]
  rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg, habs, ciSup_const]
  simp

/-- Remark 8.4: a bounding function `B` as in Alpöge's announcement gives Theorem 8.1 for
`k ≥ 7` with `k ≠ 8`, with explicit constants: every solution has `|xᵢ| ≤ B (1, 1, 1)` and
`k ≤ 2 B (1, 1, 1)`. When `B` is computable, as in `AlpogeFourTermHeightBound`, these constants
are explicit. -/
theorem fourTerm_signedPowers_bounds_of_alpoge {B : ℕ × ℤ × ℕ → ℕ} (hB : AlpogeHeightBound B) :
    ∀ p ∈ {p : (Fin 4 → ℤ) × ℕ | (7 ≤ p.2 ∧ p.2 ≠ 8) ∧ (∀ i, p.1 i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : ℤˣ,
        p.1 0 ^ p.2 + p.1 1 ^ p.2 + (e : ℤ) * p.1 2 ^ p.2 = p.1 3 ^ p.2 ∧
        NoVanishingSubsum Finset.univ ![p.1 0 ^ p.2, p.1 1 ^ p.2, (e : ℤ) * p.1 2 ^ p.2,
          -(p.1 3 ^ p.2)]},
      (∀ i, |p.1 i| ≤ B (1, 1, 1)) ∧ p.2 ≤ 2 * B (1, 1, 1) := by
  classical
  rintro ⟨x, k⟩ ⟨⟨hk, hk8⟩, hx, hg, e, heq, hsub⟩
  dsimp only at hk hk8 hx hg heq hsub ⊢
  let c : Fin 4 → ℤ := ![1, 1, (e : ℤ), -1]
  let u (i : Fin 4) : ℤ := c i * x i ^ k
  have hu : u = ![x 0 ^ k, x 1 ^ k, (e : ℤ) * x 2 ^ k, -(x 3 ^ k)] := by
    funext i
    fin_cases i <;> simp [u, c]
  have hsum : (∑ i, u i) = 0 := by
    rw [Fin.sum_univ_four, hu]
    simp [heq]
  have hsub' : NoVanishingSubsum Finset.univ u := hu ▸ hsub
  have hpair (i j : Fin 4) (hij : i ≠ j) : u i + u j ≠ 0 := by
    have hproper : ({i, j} : Finset (Fin 4)) ⊂ Finset.univ := by
      refine ssubset_of_subset_of_ne (Finset.subset_univ _) fun h ↦ ?_
      simpa [hij] using congrArg Finset.card h
    simpa only [Finset.sum_pair hij] using hsub' {i, j} (by simp) hproper
  have hgcd : Finset.univ.gcd x = 1 := by
    have hcast : ((Finset.univ.gcd x).natAbs : ℤ) = Finset.univ.gcd x :=
      (Int.natCast_natAbs _).trans (abs_of_nonneg Finset.Int.finsetGcd_nonneg)
    have hd : (Finset.univ.gcd x).natAbs ∣ 1 := by
      rw [← hg]
      apply Finset.dvd_gcd
      intro j hj
      apply Int.natCast_dvd.mp
      rw [hcast]
      exact Finset.gcd_dvd hj
    rw [← hcast, Nat.dvd_one.mp hd, Nat.cast_one]
  have hc (i : Fin 4) : |c i| = 1 := by
    fin_cases i <;> simp [c, Int.abs_eq_natAbs]
  have habs (i : Fin 4) : |u i| = |x i| ^ k := by
    simp [u, abs_mul, hc i, abs_pow]
  -- The height bound, applied over `ℚ` to the coefficients `(1, 1, ±1, -1)`.
  let M : ℤ := ⨆ i, |x i|
  have hM : M ≤ B (1, 1, 1) := by
    have h := hB ℚ (((↑) : ℤ → ℚ) ∘ c) (fun i ↦ by fin_cases i <;> simp [c]) k hk hk8
      (((↑) : ℤ → ℚ) ∘ x)
      (by simp only [Function.comp_apply]; exact_mod_cast (show ∑ i, c i * x i ^ k = 0 from hsum))
      (fun i j hij ↦ by
        simp only [Function.comp_apply]
        exact_mod_cast (show c i * x i ^ k + c j * x j ^ k ≠ 0 from hpair i j hij))
    rw [Module.finrank_self, NumberField.discr_rat, ceil_mulHeight_signs e,
      Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd] at h
    exact_mod_cast h
  have hle (i : Fin 4) : |x i| ≤ M := Finite.le_ciSup (fun j ↦ |x j|) i
  refine ⟨fun i ↦ (hle i).trans hM, ?_⟩
  -- The terms of largest absolute value cannot cancel among themselves.
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ |x j|)
  let I := Finset.univ.filter fun i ↦ |x i| = M
  have hI : I.Nonempty := ⟨i₀, by simp [I, M, hi₀]⟩
  have hM1 : 1 ≤ M := (Int.one_le_abs (hx i₀)).trans (hle i₀)
  have hk0 : 0 < k := by omega
  have hIuniv : I ≠ Finset.univ := by
    intro hIu
    have hall (i : Fin 4) : |x i| = M := by
      simpa [I] using (Finset.ext_iff.mp hIu i).mpr (Finset.mem_univ i)
    have hMdvd : M ∣ 1 := by
      rw [← hgcd]
      exact Finset.dvd_gcd fun i _ ↦ (hall i ▸ abs_dvd_self (x i))
    have hM1' : M = 1 := Int.eq_one_of_dvd_one (by omega) hMdvd
    have hpm (i : Fin 4) : u i = 1 ∨ u i = -1 := by
      have := habs i
      rw [hall i, hM1', one_pow] at this
      exact abs_eq (zero_le_one) |>.mp this
    have h01 := hpair 0 1 (by decide)
    have h02 := hpair 0 2 (by decide)
    have h03 := hpair 0 3 (by decide)
    rw [Fin.sum_univ_four] at hsum
    rcases hpm 0 with h0 | h0 <;> rcases hpm 1 with h1 | h1 <;> rcases hpm 2 with h2 | h2 <;>
      rcases hpm 3 with h3 | h3 <;> omega
  have hIsum : (∑ i ∈ I, u i) ≠ 0 :=
    hsub' I hI (ssubset_of_subset_of_ne (Finset.subset_univ _) hIuniv)
  have hdvd : M ^ k ∣ ∑ i ∈ I, u i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hi' : |x i| = M := (Finset.mem_filter.mp hi).2
    rw [← hi', ← habs i]
    exact (abs_dvd_abs _ _).mp dvd_rfl |>.trans (by simp)
  have hlow : M ^ k ≤ |∑ i ∈ I, u i| :=
    Int.le_of_dvd (abs_pos.mpr hIsum) ((dvd_abs _ _).mpr hdvd)
  have hrest : ∑ i ∈ I, u i = -∑ i ∈ Finset.univ.filter (fun i ↦ ¬ |x i| = M), u i := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ |x i| = M) u
    rw [hsum] at this
    exact eq_neg_of_add_eq_zero_left this
  have hcard : (Finset.univ.filter (fun i ↦ ¬ |x i| = M)).card ≤ 3 := by
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
      (fun i ↦ |x i| = M)
    rw [Finset.card_univ, Fintype.card_fin] at h4
    have hpos : 0 < (Finset.univ.filter fun i ↦ |x i| = M).card := hI.card_pos
    omega
  have hup : |∑ i ∈ Finset.univ.filter (fun i ↦ ¬ |x i| = M), u i| ≤ 3 * (M - 1) ^ k := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ |x i| = M), (M - 1) ^ k := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hne : |x i| ≠ M := (Finset.mem_filter.mp hi).2
        rw [habs i]
        exact pow_le_pow_left₀ (abs_nonneg _) (by have := hle i; omega) k
      _ = (Finset.univ.filter (fun i ↦ ¬ |x i| = M)).card * (M - 1) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (M - 1) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by omega) k)
        exact_mod_cast hcard
  have hkey : M ^ k ≤ 3 * (M - 1) ^ k := by
    rw [hrest, abs_neg] at hlow
    exact hlow.trans hup
  -- Bernoulli's inequality turns `M^k ≤ 3 (M - 1)^k` into `k ≤ 2 (M - 1)`.
  have hM2 : 2 ≤ M := by
    by_contra h
    have hM1' : M = 1 := by omega
    rw [hM1', sub_self, zero_pow hk0.ne', mul_zero, one_pow] at hkey
    omega
  have hkM : (k : ℝ) ≤ 2 * ((M : ℝ) - 1) := by
    have hd : (1 : ℝ) ≤ (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
      linarith
    have hdpos : (0 : ℝ) < (M : ℝ) - 1 := by linarith
    have hkeyR : (M : ℝ) ^ k ≤ 3 * ((M : ℝ) - 1) ^ k := by exact_mod_cast hkey
    have hratio : (1 + 1 / ((M : ℝ) - 1)) ^ k ≤ 3 := by
      have heq' : (1 + 1 / ((M : ℝ) - 1)) = (M : ℝ) / ((M : ℝ) - 1) := by
        field_simp
        ring
      rw [heq', div_pow, div_le_iff₀ (pow_pos hdpos k)]
      exact hkeyR
    have hbern := one_add_mul_le_pow (a := 1 / ((M : ℝ) - 1))
      (by have : (0 : ℝ) ≤ 1 / ((M : ℝ) - 1) := by positivity
          linarith) k
    have h2 : (k : ℝ) * (1 / ((M : ℝ) - 1)) ≤ 2 := by linarith
    rw [mul_one_div, div_le_iff₀ hdpos] at h2
    linarith
  have hMB : (M : ℝ) ≤ (B (1, 1, 1) : ℝ) := by exact_mod_cast hM
  have hkB : (k : ℝ) ≤ 2 * (B (1, 1, 1) : ℝ) := by linarith
  exact_mod_cast hkB

/-- Remark 8.4: Alpöge's announced bound gives the conclusion of Theorem 8.1 for every
`k ≥ 7` with `k ≠ 8`. -/
theorem finite_fourTerm_signedPowers_of_alpoge (hA : AlpogeFourTermHeightBound) :
    {p : (Fin 4 → ℤ) × ℕ | (7 ≤ p.2 ∧ p.2 ≠ 8) ∧ (∀ i, p.1 i ≠ 0) ∧
      Finset.univ.gcd (fun i ↦ (p.1 i).natAbs) = 1 ∧ ∃ e : ℤˣ,
        p.1 0 ^ p.2 + p.1 1 ^ p.2 + (e : ℤ) * p.1 2 ^ p.2 = p.1 3 ^ p.2 ∧
        NoVanishingSubsum Finset.univ ![p.1 0 ^ p.2, p.1 1 ^ p.2, (e : ℤ) * p.1 2 ^ p.2,
          -(p.1 3 ^ p.2)]}.Finite := by
  obtain ⟨B, -, hB⟩ := hA
  have hbox := Set.Finite.pi' (t := fun _ : Fin 4 ↦ Set.Icc (-(B (1, 1, 1) : ℤ)) (B (1, 1, 1)))
    (fun _ ↦ Set.finite_Icc _ _)
  refine (hbox.prod (Set.finite_Iic (2 * B (1, 1, 1)))).subset fun p hp ↦ ?_
  obtain ⟨hx, hk⟩ := fourTerm_signedPowers_bounds_of_alpoge hB p hp
  exact ⟨fun i ↦ abs_le.mp (hx i), hk⟩

end AbcDConjecture.Remarks
