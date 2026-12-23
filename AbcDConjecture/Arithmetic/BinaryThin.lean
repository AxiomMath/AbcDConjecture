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
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.Arithmetic.ShortPairs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.Basic

/-! # Thin specializations of reduced binary forms -/

namespace AbcDConjecture.Arithmetic

open UniqueFactorizationMonoid Polynomial

private noncomputable abbrev binaryValue (f : ℤ[X]) (d : ℕ) (s t : ℤ) : ℤ :=
  MvPolynomial.eval ![s, t] (f.homogenize d)

private theorem binaryValue_mul (g q : ℤ[X]) {m n : ℕ}
    (hm : g.natDegree ≤ m) (hn : q.natDegree ≤ n) (s t : ℤ) :
    binaryValue (g * q) (m + n) s t = binaryValue g m s t * binaryValue q n s t := by
  simp only [binaryValue, homogenize_mul _ _ hm hn, map_mul]

private theorem binaryValue_linear {g : ℤ[X]} (hg : g.natDegree ≤ 1) (s t : ℤ) :
    binaryValue g 1 s t = g.coeff 1 * s + g.coeff 0 * t := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hg]
  simp only [binaryValue, homogenize_add, homogenize_C_mul, homogenize_X (by decide : 1 ≠ 0),
    homogenize_C, Nat.sub_self, pow_zero, mul_one, pow_one, map_add, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem binaryValue_bound (f : ℤ[X]) (d : ℕ) :
    ∃ A : ℕ, 0 < A ∧ ∀ s t : ℤ,
      (binaryValue f d s t).natAbs ≤ A * (max s.natAbs t.natAbs) ^ d := by
  classical
  let F := f.homogenize d
  let A := ∑ m ∈ F.support, (F.coeff m).natAbs
  refine ⟨A + 1, Nat.succ_pos _, fun s t ↦ ?_⟩
  let M := max s.natAbs t.natAbs
  change (MvPolynomial.eval ![s, t] F).natAbs ≤ (A + 1) * M ^ d
  rw [MvPolynomial.eval_eq']
  calc
    _ ≤ ∑ m ∈ F.support, (F.coeff m * ∏ i : Fin 2, (![s, t] : Fin 2 → ℤ) i ^ m i).natAbs := by
      exact Int.natAbs_sum_le _ _
    _ ≤ ∑ m ∈ F.support, (F.coeff m).natAbs * M ^ d := by
      apply Finset.sum_le_sum
      intro m hm
      have hsum := (isHomogeneous_homogenize f (n := d)).degree_eq_sum_deg_support hm
      have hdeg : m 0 + m 1 = d := by
        change d = m.sum (fun _ n ↦ n) at hsum
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hsum
        exact hsum.symm
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.natAbs_mul, Int.natAbs_pow]
      apply Nat.mul_le_mul_left
      rw [← hdeg, pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left ..) _)
        (Nat.pow_le_pow_left (le_max_right ..) _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)

private theorem binaryValue_cast {f : ℤ[X]} {d : ℕ} (hd : f.natDegree ≤ d)
    (s t : ℤ) (ht : t ≠ 0) :
    (binaryValue f d s t : ℚ) = (f.map (Int.castRingHom ℚ)).eval ((s : ℚ) / t) * (t : ℚ) ^ d := by
  let φ := Int.castRingHom ℚ
  have hmap : MvPolynomial.map φ (f.homogenize d) = (f.map φ).homogenize d := by
    ext m
    simp only [MvPolynomial.coeff_map, coeff_homogenize, coeff_map]
    split <;> simp
  have hvec : (fun i ↦ φ ((![s, t] : Fin 2 → ℤ) i)) = ![(s : ℚ), (t : ℚ)] := by
    funext i
    fin_cases i <;> rfl
  change φ (MvPolynomial.eval ![s, t] (f.homogenize d)) = _
  rw [← MvPolynomial.eval₂_id, MvPolynomial.hom_eval₂, RingHom.comp_id,
    hvec, MvPolynomial.eval₂_eq_eval_map, hmap]
  exact eval_homogenize (natDegree_map_le.trans hd) _ (by simpa using ht)

private theorem binaryValue_nonzero_above {f : ℤ[X]} (hf : f ≠ 0) {d : ℕ}
    (hd : f.natDegree ≤ d) : ∃ T : ℕ, ∀ s t : ℤ, s.natAbs.Coprime t.natAbs → t ≠ 0 →
      T < max s.natAbs t.natAbs → binaryValue f d s t ≠ 0 := by
  classical
  let P := f.map (Int.castRingHom ℚ)
  let htRat := fun q : ℚ ↦ max q.num.natAbs q.den
  -- Primitive representatives of a rational root have the same height as its reduced fraction.
  let T := P.roots.toFinset.sup htRat
  refine ⟨T, fun s t hcop ht hT hv ↦ ?_⟩
  let q : ℚ := s / t
  have hq : q ∈ P.roots.toFinset := by
    have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).mpr hf
    rw [Multiset.mem_toFinset, mem_roots hP]
    have hz := binaryValue_cast hd s t ht
    rw [hv, Int.cast_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_right (pow_ne_zero _ (by exact_mod_cast ht))
  obtain ⟨c, hc₁, hc₂⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den s ht
  change s = c * q.num at hc₁
  change t = c * (q.den : ℤ) at hc₂
  have hc : c.natAbs = 1 := by
    have hg := hcop.gcd_eq_one
    rw [hc₁, hc₂, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left] at hg
    exact Nat.eq_one_of_dvd_one ⟨_, hg.symm⟩
  have heq : max s.natAbs t.natAbs = htRat q := by
    simp [hc₁, hc₂, Int.natAbs_mul, hc, htRat]
  exact (not_lt_of_ge (Finset.le_sup (f := htRat) hq)) (heq ▸ hT)

private theorem radical_mul_le (x y : ℕ) : radical (x * y) ≤ radical x * radical y :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd

private theorem radical_prime_pow_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    radical (p ^ e) ≤ p :=
  Nat.le_of_dvd hp.pos (radical_pow_dvd.trans radical_dvd_self)

private theorem binaryValue_nonlinear {f g : ℤ[X]} {d : ℕ} (hf : f ≠ 0)
    (hd : 2 ≤ d) (hle : f.natDegree ≤ d) (hgd : g ∣ f)
    (hgi : Irreducible g) (hg₂ : 2 ≤ g.natDegree) :
    ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, ∃ s t : ℤ,
      s.natAbs.Coprime t.natAbs ∧ t ≠ 0 ∧ B < max s.natAbs t.natAbs ∧
      binaryValue f d s t ≠ 0 ∧ radical (binaryValue f d s t).natAbs ≤
        C * (max s.natAbs t.natAbs) ^ (d - 2) := by
  have hiQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hgi.isPrimitive (by omega))).mp hgi
  have hroot (r : ℚ) : (g.map (Int.castRingHom ℚ)).eval r ≠ 0 := by
    intro h
    have hdeg := degree_eq_one_of_irreducible_of_root hiQ h
    have hn := (degree_eq_iff_natDegree_eq hiQ.ne_zero).mp hdeg
    rw [natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))] at hn
    change g.natDegree = 1 at hn
    omega
  obtain ⟨p, hp, hshort⟩ := exists_short_prime_pairs g hg₂ hroot hiQ.separable
  obtain ⟨q, hfq⟩ := hgd
  have hq : q ≠ 0 := fun h ↦ hf (by simp [hfq, h])
  have hdeg : g.natDegree + q.natDegree ≤ d := by rwa [hfq, natDegree_mul hgi.ne_zero hq] at hle
  obtain ⟨A, hA, hbound⟩ := binaryValue_bound f d
  obtain ⟨T, hT⟩ := binaryValue_nonzero_above hf hle
  refine ⟨p * A, Nat.mul_pos hp.pos hA, fun B ↦ ?_⟩
  obtain ⟨s, t, e, hcop, ht, hlarge, hpow, hdiv⟩ := hshort (max B T)
  let M := max s.natAbs t.natAbs
  have hv := hT s t hcop ht ((le_max_right B T).trans_lt hlarge)
  refine ⟨s, t, hcop, ht, (le_max_left B T).trans_lt hlarge, hv, ?_⟩
  have hdv : (p : ℤ) ^ e ∣ binaryValue f d s t := by
    have heq : d = g.natDegree + (d - g.natDegree) := by omega
    have hval := binaryValue_mul g q (m := g.natDegree) (n := d - g.natDegree)
      le_rfl (by omega) s t
    rw [← hfq, ← heq] at hval
    rw [hval]
    exact hdiv.trans (dvd_mul_right _ _)
  obtain ⟨w, hw⟩ : p ^ e ∣ (binaryValue f d s t).natAbs := by
    rw [← Int.natCast_dvd, Nat.cast_pow]
    exact hdv
  have hw₀ : w ≠ 0 := by
    intro h
    exact hv (Int.natAbs_eq_zero.mp (by simp [hw, h]))
  -- Remove the large prime power before bounding the cofactor's radical.
  have hcancel : M ^ 2 * w ≤ M ^ 2 * (A * M ^ (d - 2)) := calc
    _ ≤ p ^ e * w := Nat.mul_le_mul_right w hpow
    _ = (binaryValue f d s t).natAbs := hw.symm
    _ ≤ A * M ^ d := hbound s t
    _ = _ := by
      conv_lhs => rw [show d = 2 + (d - 2) by omega, pow_add]
      ac_rfl
  have hM : 0 < M := (Nat.zero_le _).trans_lt hlarge
  have hwle := Nat.le_of_mul_le_mul_left hcancel (pow_pos hM 2)
  rw [hw]
  calc
    _ ≤ radical (p ^ e) * radical w := radical_mul_le _ _
    _ ≤ p * (A * M ^ (d - 2)) := Nat.mul_le_mul (radical_prime_pow_le hp e)
      ((Nat.radical_le_self_iff.mpr hw₀).trans hwle)
    _ = _ := (mul_assoc ..).symm

private theorem radical_linear_pairs (a b c h : ℤ) (ha : a ≠ 0)
    (hD : a * h - b * c ≠ 0) (B : ℕ) :
    ∃ s t : ℤ, s.natAbs.Coprime t.natAbs ∧ t ≠ 0 ∧ B < max s.natAbs t.natAbs ∧
      radical ((a * s + b * t) * (c * s + h * t)).natAbs ≤ 2 * (a * h - b * c).natAbs := by
  let D := a * h - b * c
  let K := (a.natAbs + b.natAbs) * B + a.natAbs
  let k := K.size
  have hK : K < 2 ^ k := Nat.lt_size_self K
  -- Apply the adjugate of the coefficient matrix to `(2 ^ k, 1)`.
  let u : ℤ := h * 2 ^ k - b
  let v : ℤ := a - c * 2 ^ k
  have huD : a * u + b * v = D * 2 ^ k := by dsimp [u, v, D]; ring
  have hvD : c * u + h * v = D := by dsimp [u, v, D]; ring
  have hv : v ≠ 0 := by
    intro H
    have hh : a = c * 2 ^ k := sub_eq_zero.mp H
    have hc : c ≠ 0 := fun hc ↦ ha (by simp [hh, hc])
    have hn : 2 ^ k ≤ a.natAbs := by
      calc
        _ ≤ c.natAbs * 2 ^ k := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)
        _ = _ := by rw [hh, Int.natAbs_mul, Int.natAbs_pow]; rfl
    exact (not_lt_of_ge hn) ((Nat.le_add_left ..).trans_lt hK)
  let G := u.gcd v
  have hG : 0 < G := Int.gcd_pos_of_ne_zero_right u hv
  let s := u / (G : ℤ)
  let t := v / (G : ℤ)
  have hsG : s * (G : ℤ) = u := Int.ediv_mul_cancel (Int.gcd_dvd_left u v)
  have htG : t * (G : ℤ) = v := Int.ediv_mul_cancel (Int.gcd_dvd_right u v)
  have ht : t ≠ 0 := by
    intro H
    exact hv (by simpa [H] using htG.symm)
  let L := a * s + b * t
  let W := c * s + h * t
  have hWL : W * (G : ℤ) = D := by
    calc
      _ = c * (s * (G : ℤ)) + h * (t * (G : ℤ)) := by dsimp [W]; ring
      _ = _ := by rw [hsG, htG, hvD]
  have hW₀ : W ≠ 0 := fun H ↦ hD (by simpa [H] using hWL.symm)
  have hLG : L * (G : ℤ) = D * 2 ^ k := by
    calc
      _ = a * (s * (G : ℤ)) + b * (t * (G : ℤ)) := by dsimp [L]; ring
      _ = _ := by rw [hsG, htG, huD]
  -- After division by the gcd the quotient of the two linear values is still `2 ^ k`.
  have hL : L = W * 2 ^ k := by
    apply mul_right_cancel₀ (show (G : ℤ) ≠ 0 by exact_mod_cast hG.ne')
    rw [hLG, mul_right_comm, hWL]
  have hheight : B < max s.natAbs t.natAbs := by
    by_contra! H
    have hlow : 2 ^ k ≤ L.natAbs := by
      calc
        _ ≤ W.natAbs * 2 ^ k := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hW₀)
        _ = _ := by rw [hL, Int.natAbs_mul, Int.natAbs_pow]; rfl
    have hupper : L.natAbs ≤ (a.natAbs + b.natAbs) * B := calc
      _ ≤ a.natAbs * s.natAbs + b.natAbs * t.natAbs := by
        simpa only [Int.natAbs_mul] using Int.natAbs_add_le (a * s) (b * t)
      _ ≤ _ := by
        rw [add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ ((le_max_left ..).trans H))
          (Nat.mul_le_mul_left _ ((le_max_right ..).trans H))
    exact (not_lt_of_ge (hlow.trans (hupper.trans (Nat.le_add_right ..)))) hK
  refine ⟨s, t, Int.gcd_div_gcd_div_gcd hG, ht, hheight, ?_⟩
  have hWD : W.natAbs ≤ D.natAbs := Int.natAbs_le_of_dvd_ne_zero ⟨G, hWL.symm⟩ hD
  change radical (L * W).natAbs ≤ 2 * D.natAbs
  have heq : (L * W).natAbs = 2 ^ k * W.natAbs ^ 2 := by
    rw [hL, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, pow_two]
    change W.natAbs * 2 ^ k * W.natAbs = _
    ac_rfl
  calc
    _ = _ := congrArg radical heq
    _ ≤ radical (2 ^ k) * radical (W.natAbs ^ 2) := radical_mul_le _ _
    _ ≤ _ := Nat.mul_le_mul (radical_prime_pow_le Nat.prime_two k)
      ((Nat.le_of_dvd (Int.natAbs_pos.mpr hW₀) (radical_pow_dvd.trans radical_dvd_self)).trans hWD)

private theorem linear_factors_det {f g w q : ℤ[X]}
    (hs : (f.map (Int.castRingHom ℚ)).Separable) (hf : f = g * w * q)
    (hg : g.natDegree = 1) (hw : w.natDegree ≤ 1) :
    g.coeff 1 * w.coeff 0 - g.coeff 0 * w.coeff 1 ≠ 0 := by
  intro hdet
  let a : ℚ := g.coeff 1
  let b : ℚ := g.coeff 0
  let c : ℚ := w.coeff 1
  let h : ℚ := w.coeff 0
  let r := -b / a
  have ha : a ≠ 0 := by
    have hn : g.coeff 1 ≠ 0 := by
      rw [← hg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hg)
    dsimp [a]
    exact_mod_cast hn
  have hdetQ : a * h - b * c = 0 := by
    dsimp [a, b, c, h]
    exact_mod_cast hdet
  have hgroot : (X - C r) ∣ g.map (Int.castRingHom ℚ) := by
    rw [dvd_iff_isRoot, IsRoot.def]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hg.le]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul,
      eval_C, eval_X]
    change a * (-b / a) + b = 0
    rw [mul_comm a, div_mul_cancel₀ _ ha, neg_add_cancel]
  have hwroot : (X - C r) ∣ w.map (Int.castRingHom ℚ) := by
    rw [dvd_iff_isRoot, IsRoot.def]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hw]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul,
      eval_C, eval_X]
    change c * (-b / a) + h = 0
    field_simp
    linear_combination hdetQ
  have hdvd : (X - C r) * (X - C r) ∣ f.map (Int.castRingHom ℚ) := by
    rw [hf, Polynomial.map_mul, Polynomial.map_mul]
    exact (mul_dvd_mul hgroot hwroot).trans (dvd_mul_right _ _)
  have hu := isUnit_of_self_mul_dvd_separable hs hdvd
  have hdeg := natDegree_eq_zero_of_isUnit hu
  rw [natDegree_X_sub_C] at hdeg
  exact Nat.one_ne_zero hdeg

private theorem exists_nonconstant_irreducible_dvd {f : ℤ[X]} (hf : 0 < f.natDegree) :
    ∃ g : ℤ[X], Irreducible g ∧ g ∣ f ∧ 0 < g.natDegree := by
  have hp : 0 < f.primPart.natDegree := by rwa [natDegree_primPart]
  obtain ⟨g, hi, hg⟩ := exists_irreducible_of_degree_pos (natDegree_pos_iff_degree_pos.mp hp)
  refine ⟨g, hi, hg.trans (primPart_dvd _), Nat.pos_of_ne_zero (fun h ↦ hi.not_isUnit ?_)⟩
  have hprim := isPrimitive_of_dvd (isPrimitive_primPart f) hg
  have heq := eq_C_of_natDegree_eq_zero h
  rw [heq]
  exact (hprim _ (heq ▸ dvd_refl g)).map C

private theorem linear_factors {f : ℤ[X]} (hf : f ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    (hle : f.natDegree ≤ d) (hge : d ≤ f.natDegree + 1)
    (hnon : ¬ ∃ g : ℤ[X], Irreducible g ∧ g ∣ f ∧ 2 ≤ g.natDegree) :
    ∃ g w q : ℤ[X], f = g * w * q ∧ g.natDegree = 1 ∧ w.natDegree ≤ 1 ∧
      q.natDegree ≤ d - 2 := by
  have hlin (g : ℤ[X]) (hi : Irreducible g) (hgf : g ∣ f) (hg : 0 < g.natDegree) :
      g.natDegree = 1 := by
    by_contra! h
    exact hnon ⟨g, hi, hgf, by omega⟩
  obtain ⟨g, hgi, hgd, hgpos⟩ := exists_nonconstant_irreducible_dvd
    (show 0 < f.natDegree by omega)
  have hg := hlin g hgi hgd hgpos
  obtain ⟨p, hp⟩ := hgd
  have hp₀ : p ≠ 0 := fun h ↦ hf (by simp [hp, h])
  have hdeg : f.natDegree = 1 + p.natDegree := by
    conv_lhs => rw [hp, natDegree_mul hgi.ne_zero hp₀, hg]
  by_cases heq : d = f.natDegree
  · obtain ⟨w, hwi, hwd, hwpos⟩ := exists_nonconstant_irreducible_dvd
      (show 0 < p.natDegree by omega)
    have hwf : w ∣ f := hwd.trans (hp ▸ dvd_mul_left p g)
    have hw := hlin w hwi hwf hwpos
    obtain ⟨q, hq⟩ := hwd
    have hq₀ : q ≠ 0 := fun h ↦ hp₀ (by simp [hq, h])
    have hpdeg : p.natDegree = 1 + q.natDegree := by
      conv_lhs => rw [hq, natDegree_mul hwi.ne_zero hq₀, hw]
    exact ⟨g, w, q, by rw [hp, hq, mul_assoc], hg, hw.le, by omega⟩
  · -- Homogenizing the constant factor `1` to degree one supplies the factor at infinity.
    exact ⟨g, 1, p, by simpa using hp, hg, by simp, by omega⟩

/-- Granville's binary specialization lemma, including a possible mark at infinity. -/
public theorem exists_thin_binary_values (f : Polynomial ℤ)
    (hf : f ≠ 0) (hs : (f.map (Int.castRingHom ℚ)).Separable) (d : ℕ) (hd : 2 ≤ d)
    (hle : f.natDegree ≤ d) (hge : d ≤ f.natDegree + 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ B : ℕ, ∃ s t : ℤ,
      let M := max s.natAbs t.natAbs
      let v := MvPolynomial.eval ![s, t] (f.homogenize d)
      s.natAbs.Coprime t.natAbs ∧ t ≠ 0 ∧ B < M ∧ v ≠ 0 ∧
      radical v.natAbs ≤ C * M ^ (d - 2) := by
  by_cases hnon : ∃ g : ℤ[X], Irreducible g ∧ g ∣ f ∧ 2 ≤ g.natDegree
  · obtain ⟨g, hgi, hgd, hg₂⟩ := hnon
    exact binaryValue_nonlinear hf hd hle hgd hgi hg₂
  · obtain ⟨g, w, q, hfq, hg, hw, hq⟩ := linear_factors hf hd hle hge hnon
    let a := g.coeff 1
    let b := g.coeff 0
    let c := w.coeff 1
    let h := w.coeff 0
    let D := a * h - b * c
    have ha : a ≠ 0 := by
      change g.coeff 1 ≠ 0
      rw [← hg, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hg)
    have hD : D ≠ 0 := linear_factors_det hs hfq hg hw
    obtain ⟨A, hA, hbound⟩ := binaryValue_bound q (d - 2)
    obtain ⟨T, hT⟩ := binaryValue_nonzero_above hf hle
    refine ⟨2 * D.natAbs * A, Nat.mul_pos (Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hD)) hA,
      fun B ↦ ?_⟩
    obtain ⟨s, t, hcop, ht, hlarge, hrad⟩ := radical_linear_pairs a b c h ha hD (max B T)
    let v := binaryValue f d s t
    let R := binaryValue q (d - 2) s t
    let L := (a * s + b * t) * (c * s + h * t)
    have hv := hT s t hcop ht ((le_max_right B T).trans_lt hlarge)
    have hvLR : v = L * R := by
      have hval := binaryValue_mul (g * w) q (m := 1 + 1) (n := d - 2)
        (natDegree_mul_le.trans (Nat.add_le_add hg.le hw)) hq s t
      rw [← hfq, show (1 + 1) + (d - 2) = d by omega, binaryValue_mul g w hg.le hw,
        binaryValue_linear hg.le, binaryValue_linear hw] at hval
      exact hval
    have hR : R ≠ 0 := by
      intro H
      apply hv
      change v = 0
      rw [hvLR, H, mul_zero]
    refine ⟨s, t, hcop, ht, (le_max_left B T).trans_lt hlarge, hv, ?_⟩
    change radical v.natAbs ≤ _
    rw [hvLR, Int.natAbs_mul]
    calc
      _ ≤ radical L.natAbs * radical R.natAbs := radical_mul_le _ _
      _ ≤ (2 * D.natAbs) * (A * (max s.natAbs t.natAbs) ^ (d - 2)) :=
        Nat.mul_le_mul hrad ((Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hR)).trans
          (hbound s t))
      _ = _ := (mul_assoc ..).symm

end AbcDConjecture.Arithmetic
