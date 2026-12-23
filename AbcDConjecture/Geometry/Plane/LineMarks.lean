/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.CancellationLine
public import AbcDConjecture.Vojta.Unbounded.Four.ExceptionalLocus
import AbcDConjecture.Geometry.Plane.Parameter
import AbcDConjecture.Geometry.Plane.PolynomialHeight
import AbcDConjecture.Identities.RootCount
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Boundary intersections of a line in the four-term plane -/

public section

open AbcDConjecture.Transcendence (qbar)
open AbcDConjecture.Vojta.Unbounded.Four
open scoped BigOperators IntermediateField

namespace AbcDConjecture.Plane

open MvPolynomial (C X)

private theorem exponent_degree_le_one (d : Fin 2 →₀ ℕ)
    (h : d.sum (fun _ e ↦ e) ≤ 1) : d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
  have he (e : Fin 2 →₀ ℕ) (h0 : d 0 = e 0) (h1 : d 1 = e 1) : d = e := by
    ext k
    fin_cases k
    · exact h0
    · exact h1
  by_cases h0 : d 0 = 0
  · by_cases h1 : d 1 = 0
    · exact Or.inl (he 0 h0 h1)
    · exact Or.inr (Or.inr (he _ (by simpa) (by simp; omega)))
  · exact Or.inr (Or.inl (he _ (by simp; omega) (by simp; omega)))

private theorem line_equation (s : Curve) (hm : s.m = 1) :
    ∃ (i j : Fin 2) (d a b : qbar), i ≠ j ∧ d ≠ 0 ∧
      s.poly = C d * (X j - (C a + C b * X i)) := by
  let A := s.poly.coeff 0
  let B := s.poly.coeff (Finsupp.single 0 1)
  let D := s.poly.coeff (Finsupp.single 1 1)
  have hexp : s.poly = C A + C B * X 0 + C D * X 1 := by
    classical
    have hd : (Finsupp.single (0 : Fin 2) (1 : ℕ)) ≠ Finsupp.single 1 1 := by
      intro h
      simpa using DFunLike.congr_fun h 0
    have hd0 (i : Fin 2) : 0 ≠ Finsupp.single i (1 : ℕ) := by
      intro h
      simpa using DFunLike.congr_fun h i
    ext e
    by_cases he : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1
    · rcases he with rfl | rfl | rfl <;>
        simp [A, B, D, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          hd, Ne.symm hd, hd0]
    · have hz : s.poly.coeff e = 0 := by
        by_contra hn
        apply he
        apply exponent_degree_le_one
        exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)).trans
          (le_of_eq hm)
      push Not at he
      simp [hz, Ne.symm he.1, Ne.symm he.2.1, Ne.symm he.2.2, MvPolynomial.coeff_C,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  have factor (i j : Fin 2) (u v : qbar) (hv : v ≠ 0) :
      C A + C u * X i + C v * X j =
        C v * (X j - (C (-A / v) + C (-u / v) * X i)) := by
    have ha : v * (-A / v) = -A := by field_simp
    have hb : v * (-u / v) = -u := by field_simp
    rw [mul_sub, mul_add, ← mul_assoc, ← map_mul, ← map_mul, ha, hb, map_neg, map_neg]
    ring
  by_cases hD : D = 0
  · have hB : B ≠ 0 := by
      intro hB
      rw [Curve.m, hexp] at hm
      simp [hB, hD] at hm
    refine ⟨1, 0, B, -A / B, -D / B, by decide, hB, ?_⟩
    rw [hexp, add_right_comm, factor 1 0 D B hB]
  · exact ⟨0, 1, D, -A / D, -B / D, by decide, hD, hexp.trans (factor 0 1 B D hD)⟩

private theorem aeval_chi (s : Curve) (p : Poly) :
    MvPolynomial.aeval (R := qbar) s.χ p =
      (@algebraMap s.CoordRing s.Fn _ _ (Curve.instCoordRingAlgebraFn s))
        (Ideal.Quotient.mk s.ideal p) := by
  have he : MvPolynomial.aeval s.χ =
      (IsScalarTower.toAlgHom qbar s.CoordRing s.Fn).comp (Ideal.Quotient.mkₐ qbar s.ideal) := by
    ext i
    simp [Curve.χ]
  rw [he]
  rfl

private theorem aeval_chi_eq_zero (s : Curve) (p : Poly) :
    MvPolynomial.aeval s.χ p = 0 ↔ p ∈ s.ideal := by
  rw [aeval_chi, ← map_zero (@algebraMap s.CoordRing s.Fn _ _ (Curve.instCoordRingAlgebraFn s)),
    (IsFractionRing.injective s.CoordRing s.Fn).eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem chi_generates (s : Curve) (t : s.Fn) (h : ∀ i, s.χ i ∈ qbar⟮t⟯) :
    qbar⟮t⟯ = ⊤ := by
  have hmem (p : Poly) : MvPolynomial.aeval s.χ p ∈ qbar⟮t⟯ := by
    apply (show Algebra.adjoin qbar (Set.range s.χ) ≤ qbar⟮t⟯.toSubalgebra from
      Algebra.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact h i))
    rw [← MvPolynomial.aeval_range]
    exact ⟨p, rfl⟩
  apply top_unique
  intro z _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective s.CoordRing z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← aeval_chi, ← aeval_chi]
  exact (qbar⟮t⟯).div_mem (hmem p) (hmem q)

private theorem map_coords {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : Fin 2 → R) : (fun k ↦ φ (coords x k)) = coords (fun k ↦ φ (x k)) := by
  funext k
  fin_cases k <;> simp [coords]

private theorem fin_two_cases {i j : Fin 2} (hij : i ≠ j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> simp_all

private theorem lc_one_add_X (i : Fin 2) :
    MonomialOrder.lex.leadingCoeff (1 + X i : Poly) = 1 := by
  rw [add_comm, ← map_one (C (σ := Fin 2) (R := qbar)), MonomialOrder.leadingCoeff_add_of_lt]
  · exact MonomialOrder.leadingCoeff_X
  · rw [MonomialOrder.degree_C, MonomialOrder.degree_X, map_zero,
      MonomialOrder.toSyn_lt_iff_ne_zero]
    exact fun h ↦ by simpa using DFunLike.congr_fun (MonomialOrder.lex.toSyn.injective h) i

private theorem lc_X_add_X : MonomialOrder.lex.leadingCoeff (X 0 + X 1 : Poly) = 1 := by
  have hne : MonomialOrder.lex.toSyn (Finsupp.single (0 : Fin 2) 1) ≠
      MonomialOrder.lex.toSyn (Finsupp.single 1 1) := by
    intro he
    simpa using DFunLike.congr_fun (MonomialOrder.lex.toSyn.injective he) 0
  rcases lt_or_gt_of_ne hne with h | h
  · rw [add_comm, MonomialOrder.leadingCoeff_add_of_lt, MonomialOrder.leadingCoeff_X]
    simpa only [MonomialOrder.degree_X] using h
  · rw [MonomialOrder.leadingCoeff_add_of_lt, MonomialOrder.leadingCoeff_X]
    simpa only [MonomialOrder.degree_X] using h

private theorem eq_of_normalized_mem (s : Curve) (hm : s.m = 1) (p : Poly)
    (hd : p.totalDegree ≤ 1) (hl : MonomialOrder.lex.leadingCoeff p = 1)
    (hp : p ∈ s.ideal) : s.poly = p := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
  have hq : q ≠ 0 := by
    intro hq
    simp [hq] at hl
  rw [MvPolynomial.totalDegree_mul_of_isDomain hq s.valid.irr.ne_zero] at hd
  have hqdeg : q.totalDegree = 0 := by change s.poly.totalDegree = 1 at hm; omega
  have hqmonic : MonomialOrder.lex.leadingCoeff q = 1 := by
    simpa [MonomialOrder.leadingCoeff_mul, s.valid.monic] using hl
  rw [MonomialOrder.lex.eq_C_of_degree_eq_zero
    (MonomialOrder.lex.degree_eq_zero_iff_totalDegree_eq_zero.mpr hqdeg), hqmonic, map_one, one_mul]

-- The constant first coordinate marks infinity and the parameter marks zero.
private theorem count_two_iff {K : Type} [Field K] (x : Fin 4 → Polynomial K)
    (h0 : x 0 = 1) (hX : ∃ i, x i = Polynomial.X) (hn : ∀ i, x i ≠ 0) :
    geometricRootCount x = 2 ↔ ∀ z : K, z ≠ 0 → ∀ i, (x i).eval z ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := hX
  have hinfty : ∃ j, (x j).natDegree < maxCoordinateDegree x := by
    refine ⟨0, ?_⟩
    have hle : (x i).natDegree ≤ maxCoordinateDegree x := by
      unfold maxCoordinateDegree
      exact Finset.le_sup (f := fun k ↦ (x k).natDegree) (Finset.mem_univ i)
    simpa [h0] using (show 0 < maxCoordinateDegree x from by simp [hi] at hle; omega)
  let S := (∏ i, x i).roots.toFinset
  have hmem (z : K) : z ∈ S ↔ ∃ i, (x i).eval z = 0 := by
    have hprod : (∏ i, x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hn i)
    simp [S, Polynomial.mem_roots hprod, Polynomial.IsRoot, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
  have hzero : 0 ∈ S := (hmem _).mpr ⟨i, by simp [hi]⟩
  rw [geometricRootCount, ite_eq_left hinfty, show S.card + 1 = 2 ↔ S.card = 1 by omega,
    Finset.card_eq_one]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩ z hz i hi'
    have hm := (hmem z).mpr ⟨i, hi'⟩
    rw [ha, Finset.mem_singleton] at hzero hm
    exact hz (hm.trans hzero.symm)
  · intro h
    refine ⟨0, Finset.ext fun z ↦ ?_⟩
    rw [Finset.mem_singleton]
    constructor
    · intro hz
      by_contra hne
      obtain ⟨i, hi'⟩ := (hmem _).mp hz
      exact h z hne i hi'
    · rintro rfl
      exact hzero

private theorem affine_coeff_zero {K : Type} [Field K] {a b : K}
    (h : ∀ z : K, z ≠ 0 → a + b * z ≠ 0) : a = 0 ∨ b = 0 := by
  by_contra hn
  push Not at hn
  apply h (-a / b) (div_ne_zero (neg_ne_zero.mpr hn.1) hn.2)
  rw [mul_comm b, div_mul_cancel₀ _ hn.2, add_neg_cancel]

/-- The only lines with just two marked places are the three cancellation lines. -/
theorem line_marks (s : Curve) (h : s.m = 1) :
    s.g = 0 ∧ (s.r = 2 ↔ fourTermCancellationLine s.poly) := by
  obtain ⟨i, j, d, a, b, hij, hd, hp⟩ := line_equation s h
  have hcases (k : Fin 2) : k = i ∨ k = j := by
    rcases fin_two_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;> decide
  let u (k : Fin 2) : Polynomial qbar :=
    if k = i then Polynomial.X else Polynomial.C a + Polynomial.C b * Polynomial.X
  have hui : u i = Polynomial.X := ite_eq_left rfl
  have huj : u j = Polynomial.C a + Polynomial.C b * Polynomial.X := ite_eq_right hij.symm
  -- The affine equation eliminates coordinate `j` both on the curve and in its function field.
  let t := s.χ i
  have heq {R : Type} [CommRing R] [Algebra qbar R] (w : Fin 2 → R) :
      MvPolynomial.aeval w s.poly = algebraMap qbar R d *
        (w j - (algebraMap qbar R a + algebraMap qbar R b * w i)) := by
    simp [hp]
  have hu : MvPolynomial.aeval u s.poly = 0 := by
    rw [heq, hui, huj]
    simp
  have hvan (p : Poly) (hp : p ∈ s.ideal) : MvPolynomial.aeval u p = 0 := by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, hu, zero_mul]
  have hχ : s.χ j = algebraMap qbar s.Fn a + algebraMap qbar s.Fn b * t := by
    have he := (aeval_chi_eq_zero s s.poly).mpr (Ideal.mem_span_singleton_self _)
    rw [heq] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ((map_ne_zero_iff
      (algebraMap qbar s.Fn) (FaithfulSMul.algebraMap_injective qbar s.Fn)).mpr hd))
  have ht : Nonconstant qbar t := by
    -- Substitution carries any putative constant relation to the polynomial `X - C c`.
    rintro ⟨c, hc⟩
    have hm : MvPolynomial.aeval s.χ (X i - C c) = 0 := by
      simp [← hc, t]
    have hz := hvan _ ((aeval_chi_eq_zero s _).mp hm)
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Polynomial.algebraMap_apply, hui] at hz
    simpa using congrArg (fun p : Polynomial qbar ↦ p.coeff 1) hz
  have hgen := chi_generates s t (fun k ↦ by
    rcases hcases k with rfl | rfl
    · exact IntermediateField.mem_adjoin_simple_self qbar t
    · rw [hχ]
      exact add_mem (IntermediateField.algebraMap_mem _ _) (mul_mem
        (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self qbar t)))
  have hparam : (fun k ↦ Polynomial.aeval t (u k)) = s.χ := by
    funext k
    rcases hcases k with rfl | rfl
    · rw [hui, Polynomial.aeval_X]
    · simp [huj, hχ]
  -- A point of the line in the boundary complement witnesses nonzero coordinates.
  have hn (k : Fin 4) : coords u k ≠ 0 := by
    obtain ⟨w, hw, hwz⟩ := s.valid.meets
    have he : MvPolynomial.aeval w s.poly = 0 := hwz
    rw [heq] at he
    have hwj : w j = a + b * w i := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)
    have hw' : (fun l ↦ (u l).eval (w i)) = w := by
      funext l
      rcases hcases l with rfl | rfl
      · simp [hui]
      · simp [huj, hwj]
    intro hk
    apply hw k
    rw [← hw']
    change coords (fun l ↦ Polynomial.evalRingHom (w i) (u l)) k = 0
    rw [← map_coords (Polynomial.evalRingHom (w i)) u]
    simp [hk]
  have hr : s.r = geometricRootCount (coords u) := by
    have hr := (polynomial_height t ht hgen (coords u) hn (fun z ↦ ⟨0, by simp [coords]⟩)).2
    have hf : (fun k ↦ Polynomial.aeval t (coords u k)) = s.f :=
      (map_coords (Polynomial.aeval t).toRingHom u).trans (congrArg coords hparam)
    exact (congrArg (fun v ↦ (marks qbar v).ncard) hf).symm.trans hr
  have hsum : u 0 + u 1 = u i + u j := by
    rcases fin_two_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hX : ∃ k, coords u k = Polynomial.X := by
    rcases fin_two_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, hui⟩
    · exact ⟨2, hui⟩
  refine ⟨(rational_parameter t ht hgen).1, ?_⟩
  rw [hr, count_two_iff (coords u) rfl hX hn]
  -- A normalized linear equation vanishing under substitution must be the original equation.
  have hnorm (p : Poly) (hd' : p.totalDegree ≤ 1) (hl : MonomialOrder.lex.leadingCoeff p = 1) :
      MvPolynomial.aeval u p = 0 ↔ s.poly = p := by
    refine ⟨fun he ↦ eq_of_normalized_mem s h p hd' hl ((aeval_chi_eq_zero s p).mp ?_), ?_⟩
    · rw [← hparam, ← MvPolynomial.comp_aeval_apply, he, map_zero]
    · rintro rfl
      exact hu
  have hnorm₁ (k : Fin 2) : 1 + u k = 0 ↔ s.poly = 1 + X k := by
    simpa using (hnorm (1 + X k)
      ((MvPolynomial.totalDegree_add _ _).trans (by simp)) (lc_one_add_X k))
  have hnorm₂ : u 0 + u 1 = 0 ↔ s.poly = X 0 + X 1 := by
    simpa using (hnorm (X 0 + X 1)
      ((MvPolynomial.totalDegree_add _ _).trans (by simp)) lc_X_add_X)
  have huine : 1 + u i ≠ 0 := by
    rw [hui]
    intro he
    simpa using congrArg (Polynomial.eval (0 : qbar)) he
  have hor : (1 + u 0 = 0 ∨ 1 + u 1 = 0) ↔ 1 + u j = 0 := by
    rcases fin_two_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [huine]
  rw [fourTermCancellationLine, ← hnorm₁, ← hnorm₁, ← hnorm₂, ← or_assoc, hor, hsum]
  have hconst : 1 + u j = 0 ↔ a = -1 ∧ b = 0 := by
    rw [huj]
    constructor
    · intro he
      have ha : 1 + a = 0 := by simpa using congrArg (Polynomial.eval (0 : qbar)) he
      have hb : b = 0 := by
        simpa [Polynomial.coeff_one] using congrArg (fun p : Polynomial qbar ↦ p.coeff 1) he
      exact ⟨by linear_combination ha, hb⟩
    · rintro ⟨rfl, rfl⟩
      simp
  have hlin : u i + u j = 0 ↔ a = 0 ∧ b = -1 := by
    rw [hui, huj]
    constructor
    · intro he
      have ha : a = 0 := by simpa using congrArg (Polynomial.eval (0 : qbar)) he
      have hb : 1 + b = 0 := by simpa using congrArg (fun p : Polynomial qbar ↦ p.coeff 1) he
      exact ⟨ha, by linear_combination hb⟩
    · rintro ⟨rfl, rfl⟩
      rw [map_zero, zero_add, map_neg, map_one]
      ring
  rw [hconst, hlin]
  have hz3 (z : qbar) : (coords u 3).eval z = -1 - a + (-1 - b) * z := by
    change (-1 - u 0 - u 1).eval z = _
    rw [sub_sub, hsum, hui, huj]
    simp
    ring
  have hsplit (z : qbar) (hz : z ≠ 0) : (∀ k, (coords u k).eval z ≠ 0) ↔
      a + b * z ≠ 0 ∧ -1 - a + (-1 - b) * z ≠ 0 := by
    have hzi : (u i).eval z ≠ 0 := by simpa [hui] using hz
    have hzj : (u j).eval z = a + b * z := by simp [huj]
    constructor
    · intro hall
      refine ⟨?_, hz3 z ▸ hall 3⟩
      rw [← hzj]
      rcases fin_two_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hall 2
      · exact hall 1
    · rintro ⟨h₁, h₃⟩ k
      have hchart (l : Fin 2) : (u l).eval z ≠ 0 := by
        rcases hcases l with rfl | rfl
        · exact hzi
        · rwa [hzj]
      fin_cases k
      · simp [coords]
      · exact hchart 0
      · exact hchart 1
      · exact (hz3 z).symm ▸ h₃
  -- With no finite root other than zero, each remaining form is constant or a multiple of `X`.
  constructor
  · intro hall
    have h₁ := affine_coeff_zero (fun z hz ↦ ((hsplit z hz).mp (hall z hz)).1)
    have h₃ := affine_coeff_zero (fun z hz ↦ ((hsplit z hz).mp (hall z hz)).2)
    rcases h₁ with ha | hb <;> rcases h₃ with ha' | hb'
    · simp [ha] at ha'
    · exact Or.inr ⟨ha, by linear_combination -hb'⟩
    · exact Or.inl ⟨by linear_combination -ha', hb⟩
    · simp [hb] at hb'
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) z hz <;> apply (hsplit z hz).mpr <;> simp [ha, hb, hz]

end AbcDConjecture.Plane
