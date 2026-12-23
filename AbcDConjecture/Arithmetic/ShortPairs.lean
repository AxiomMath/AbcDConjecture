/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.FieldTheory.Separable
import AbcDConjecture.Arithmetic.PrimeTower
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.Basic

/-! # Short pairs with a large prime power in a binary form -/

namespace AbcDConjecture.Arithmetic

/-- A collision of residues in the square with side length `p ^ k` gives a short difference. -/
private theorem exists_short_difference {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (a : ℤ) :
    ∃ u v : ℤ, v ≠ 0 ∧ max u.natAbs v.natAbs ≤ p ^ k ∧
      (p : ℤ) ^ (k + k) ∣ u - a * v := by
  let : NeZero (p ^ (k + k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let residue (x : Fin (p ^ k + 1) × Fin (p ^ k + 1)) : ZMod (p ^ (k + k)) :=
    ((x.1.val : ℤ) - a * (x.2.val : ℤ) : ℤ)
  have hcard : Fintype.card (ZMod (p ^ (k + k))) <
      Fintype.card (Fin (p ^ k + 1) × Fin (p ^ k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hp.pos _)).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_succ _))
  obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt residue hcard
  let u : ℤ := (x.1.val : ℤ) - y.1.val
  let v : ℤ := (x.2.val : ℤ) - y.2.val
  have hu : u.natAbs ≤ p ^ k :=
    Int.natAbs_coe_sub_coe_le_of_le (Nat.le_of_lt_succ x.1.isLt) (Nat.le_of_lt_succ y.1.isLt)
  have hv : v.natAbs ≤ p ^ k :=
    Int.natAbs_coe_sub_coe_le_of_le (Nat.le_of_lt_succ x.2.isLt) (Nat.le_of_lt_succ y.2.isLt)
  have heq' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq.symm
  rw [Nat.cast_pow] at heq'
  have hdiv : (p : ℤ) ^ (k + k) ∣ u - a * v := by
    convert heq' using 1
    dsimp [u, v]
    ring
  refine ⟨u, v, ?_, max_le hu hv, hdiv⟩
  intro hv0
  have hu0 : u = 0 := by
    by_contra hu0
    have hdu : (p : ℤ) ^ (k + k) ∣ u := by simpa [hv0] using hdiv
    have hlarge : p ^ (k + k) ≤ p ^ k := by
      simpa using (Int.natAbs_le_of_dvd_ne_zero hdu hu0).trans hu
    exact (not_le_of_gt ((pow_lt_pow_iff_right₀ hp.one_lt).mpr (by omega))) hlarge
  exact hxy (Prod.ext (Fin.ext (by exact_mod_cast sub_eq_zero.mp hu0))
    (Fin.ext (by exact_mod_cast sub_eq_zero.mp hv0)))

/-- Removing the gcd costs at most `k` powers of `p` and leaves the height bound intact. -/
private theorem exists_primitive_difference {p k : ℕ} (hp : p.Prime) (a u v : ℤ) (hv : v ≠ 0)
    (hheight : max u.natAbs v.natAbs ≤ p ^ k) (hdvd : (p : ℤ) ^ (k + k) ∣ u - a * v) :
    ∃ (s t : ℤ) (e : ℕ), s.natAbs.Coprime t.natAbs ∧ t ≠ 0 ∧ k ≤ e ∧ e ≤ k + k ∧
      (max s.natAbs t.natAbs) ^ 2 ≤ p ^ e ∧ (p : ℤ) ^ e ∣ s - a * t := by
  let h := u.gcd v
  let s := u / (h : ℤ)
  let t := v / (h : ℤ)
  have hh : 0 < h := Int.gcd_pos_of_ne_zero_right u hv
  have hu' : (h : ℤ) * s = u := Int.mul_ediv_cancel' (Int.gcd_dvd_left u v)
  have hv' : (h : ℤ) * t = v := Int.mul_ediv_cancel' (Int.gcd_dvd_right u v)
  have ht : t ≠ 0 := fun ht0 ↦ hv (by simpa [ht0] using hv'.symm)
  have hle : h ≤ p ^ k := calc
    h ≤ v.natAbs := by simpa using Int.natAbs_le_of_dvd_ne_zero (Int.gcd_dvd_right u v) hv
    _ ≤ max u.natAbs v.natAbs := le_max_right _ _
    _ ≤ p ^ k := hheight
  -- Cancel only the part of the gcd that divides the modulus.
  obtain ⟨j, hj, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ (k + k)) h)
  have hpj : p ^ j ≤ h := Nat.le_of_dvd hh (hgcd ▸ Nat.gcd_dvd_right (p ^ (k + k)) h)
  have hjk : j ≤ k := (pow_le_pow_iff_right₀ hp.one_lt).mp (hpj.trans hle)
  let e := k + k - j
  have hpow : p ^ e * p ^ j = p ^ (k + k) := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hmod : (h : ℤ) * (a * t) ≡ (h : ℤ) * s [ZMOD (p : ℤ) ^ (k + k)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [← mul_assoc, mul_comm (h : ℤ) a, mul_assoc, hv', hu']
    exact hdvd
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have hcancel := hmod.cancel_left_div_gcd (pow_pos hpz _)
  have hcastgcd : Int.gcd ((p : ℤ) ^ (k + k)) (h : ℤ) = p ^ j := by
    simpa [Int.gcd_def] using hgcd
  have hpowz : (p : ℤ) ^ e * (p : ℤ) ^ j = (p : ℤ) ^ (k + k) := by exact_mod_cast hpow
  have hquot : (p : ℤ) ^ (k + k) / ((p ^ j : ℕ) : ℤ) = (p : ℤ) ^ e := by
    rw [Nat.cast_pow, ← hpowz, Int.mul_ediv_cancel _ (pow_ne_zero _ hpz.ne')]
  rw [hcastgcd, hquot] at hcancel
  refine ⟨s, t, e, Int.gcd_div_gcd_div_gcd hh, ht, by dsimp [e]; omega,
    Nat.sub_le _ _, ?_, Int.modEq_iff_dvd.mp hcancel⟩
  have hus : h * s.natAbs = u.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hu'
  have hvt : h * t.natAbs = v.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hv'
  let M := max s.natAbs t.natAbs
  have hM : h * M ≤ p ^ k := by
    change h * max s.natAbs t.natAbs ≤ p ^ k
    rw [← Nat.mul_max_mul_left, hus, hvt]
    exact hheight
  have hMp : M ≤ p ^ k := (by simpa using Nat.mul_le_mul_right M (show 1 ≤ h by omega) :
    M ≤ h * M).trans hM
  apply (mul_le_mul_iff_left₀ (pow_pos hp.pos j)).mp
  rw [hpow, pow_add]
  calc
    M ^ 2 * p ^ j ≤ M ^ 2 * h := Nat.mul_le_mul_left _ hpj
    _ = h * M * M := by ring
    _ ≤ p ^ k * p ^ k := Nat.mul_le_mul hM hMp

private theorem cast_binary_eval (g : Polynomial ℤ) {R : Type*} [CommRing R] (s t : ℤ) :
    (↑(MvPolynomial.eval ![s, t] (g.homogenize g.natDegree)) : R) =
      MvPolynomial.eval ![(s : R), (t : R)]
        ((g.map (Int.castRingHom R)).homogenize g.natDegree) := by
  rw [Polynomial.homogenize_map]
  change Int.castRingHom R (MvPolynomial.eval ![s, t] _) = _
  rw [MvPolynomial.eval₂_comp, ← MvPolynomial.eval₂_id, MvPolynomial.eval₂_map, RingHom.id_comp]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem rat_cast_binary_eval (g : Polynomial ℤ) (s t : ℤ) (ht : t ≠ 0) :
    (↑(MvPolynomial.eval ![s, t] (g.homogenize g.natDegree)) : ℚ) =
      (g.map (Int.castRingHom ℚ)).eval ((s : ℚ) / (t : ℚ)) * (t : ℚ) ^ g.natDegree := by
  rw [cast_binary_eval]
  simpa using (Polynomial.eval_homogenize (Polynomial.natDegree_map_le (p := g))
    ![(s : ℚ), (t : ℚ)] (show (t : ℚ) ≠ 0 by exact_mod_cast ht))

/-- Congruence of the first coordinate with `a * t` transfers the root divisibility. -/
private theorem dvd_binary_eval (g : Polynomial ℤ) (m : ℕ) {a s t : ℤ} (ht : t ≠ 0)
    (hmod : (m : ℤ) ∣ s - a * t) (ha : (m : ℤ) ∣ g.eval a) :
    (m : ℤ) ∣ MvPolynomial.eval ![s, t] (g.homogenize g.natDegree) := by
  have heval : MvPolynomial.eval ![a * t, t] (g.homogenize g.natDegree) =
      g.eval a * t ^ g.natDegree := by
    apply (Int.cast_injective (α := ℚ))
    rw [rat_cast_binary_eval _ _ _ ht]
    simp only [Int.cast_mul, Int.cast_pow,
      mul_div_cancel_right₀ _ (show (t : ℚ) ≠ 0 by exact_mod_cast ht), Polynomial.eval_map]
    congr 1
    exact Polynomial.eval₂_at_apply (Int.castRingHom ℚ) a
  have hst : (s : ZMod m) = ((a * t : ℤ) : ZMod m) :=
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hmod).symm
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  calc
    _ = (↑(MvPolynomial.eval ![a * t, t] (g.homogenize g.natDegree)) : ZMod m) := by
      rw [cast_binary_eval, cast_binary_eval, hst]
    _ = 0 := by
      rw [heval, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha, zero_mul]

/-- A separable factor without a rational zero admits arbitrarily large primitive pairs whose
value has a fixed-prime-power divisor at least the square of the height. -/
public theorem exists_short_prime_pairs (g : Polynomial ℤ)
    (hd : 2 ≤ g.natDegree) (hroot : ∀ r : ℚ, (g.map (Int.castRingHom ℚ)).eval r ≠ 0)
    (hs : (g.map (Int.castRingHom ℚ)).Separable) :
    ∃ p : ℕ, p.Prime ∧ ∀ B : ℕ, ∃ (s t : ℤ) (e : ℕ),
      s.natAbs.Coprime t.natAbs ∧ t ≠ 0 ∧ B < max s.natAbs t.natAbs ∧
      (max s.natAbs t.natAbs) ^ 2 ≤ p ^ e ∧
      (p : ℤ) ^ e ∣ MvPolynomial.eval ![s, t] (g.homogenize g.natDegree) := by
  obtain ⟨p, hp, htower⟩ := exists_prime_tower g (by omega) hs
  refine ⟨p, hp, ?_⟩
  intro B
  let box := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let absEval (x : ℤ × ℤ) := (MvPolynomial.eval ![x.1, x.2] (g.homogenize g.natDegree)).natAbs
  -- Choose a precision whose prime power exceeds every evaluation in the box in absolute value.
  let C := (box ×ˢ box).sup absEval
  let k := (Nat.log p C).succ
  have hC : C < p ^ k := Nat.lt_pow_succ_log_self hp.one_lt C
  obtain ⟨a, ha⟩ := htower (k + k)
  obtain ⟨u, v, hv, hheight, hdvd⟩ := exists_short_difference hp (Nat.succ_pos (Nat.log p C)) a
  obtain ⟨s, t, e, hcop, ht, hke, he, hbound, hmod⟩ :=
    exists_primitive_difference hp a u v hv hheight hdvd
  have hval : (p : ℤ) ^ e ∣ MvPolynomial.eval ![s, t] (g.homogenize g.natDegree) := by
    have hae := (pow_dvd_pow (p : ℤ) he).trans ha
    rw [← Nat.cast_pow] at hae hmod ⊢
    exact dvd_binary_eval g (p ^ e) ht hmod hae
  refine ⟨s, t, e, hcop, ht, ?_, hbound, hval⟩
  by_contra! hB
  have mem_box (z : ℤ) (hz : z.natAbs ≤ B) : z ∈ box := by
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hz
  have hle : absEval (s, t) ≤ C := Finset.le_sup (f := absEval) (Finset.mem_product.mpr
    ⟨mem_box s ((le_max_left _ _).trans hB), mem_box t ((le_max_right _ _).trans hB)⟩)
  have hnonzero : MvPolynomial.eval ![s, t] (g.homogenize g.natDegree) ≠ 0 := by
    intro hzero
    have h := rat_cast_binary_eval g s t ht
    rw [hzero, Int.cast_zero] at h
    exact (mul_ne_zero (hroot _) (pow_ne_zero _ (by exact_mod_cast ht))) h.symm
  have hpowe : p ^ e ≤ absEval (s, t) := by
    simpa [absEval] using Int.natAbs_le_of_dvd_ne_zero hval hnonzero
  exact (not_le_of_gt hC) ((pow_le_pow_iff_right₀ hp.one_lt).mpr hke |>.trans (hpowe.trans hle))

end AbcDConjecture.Arithmetic
