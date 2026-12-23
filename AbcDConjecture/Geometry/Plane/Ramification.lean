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
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Geometry.Plane.Parameter
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finsupp.Defs
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Order.Preorder.Finsupp
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Basic

/-! # Ramification losses on a finite union of rational fibres -/

public section

open AbcDConjecture.Vojta.Unbounded.Four
open scoped IntermediateField

namespace AbcDConjecture.Plane

open Polynomial
open scoped BigOperators

section PolynomialFibres

variable {K : Type*} [Field K]

/-- The dehomogenization of the equation of a target fibre. -/
private noncomputable def fibreForm (a b : Polynomial K) : Option K → Polynomial K
  | none => b
  | some c => a - C c * b

/-- Multiplicity of a zero after homogenizing to degree `d`. -/
private noncomputable def projectiveMultiplicity (d : ℕ) (p : Polynomial K) : Option K → ℕ
  | none => d - p.natDegree
  | some x => p.rootMultiplicity x

/-- The distinct zeros of a polynomial homogenized to degree `d`. -/
private noncomputable def projectiveRoots (d : ℕ) (p : Polynomial K) : Finset (Option K) := by
  classical
  exact if p.natDegree < d then p.roots.toFinset.insertNone
    else p.roots.toFinset.map Function.Embedding.some

private theorem mem_projectiveRoots {d : ℕ} {p : Polynomial K} (hp : p ≠ 0) (x : Option K) :
    x ∈ projectiveRoots d p ↔ 0 < projectiveMultiplicity d p x := by
  classical
  cases x <;> by_cases hd : p.natDegree < d <;>
    simp [projectiveRoots, projectiveMultiplicity, hd, rootMultiplicity_pos hp, mem_roots hp]

private theorem sum_projectiveMultiplicity {d : ℕ} {p : Polynomial K} [IsAlgClosed K]
    (hd : p.natDegree ≤ d) :
    ∑ x ∈ projectiveRoots d p, projectiveMultiplicity d p x = d := by
  classical
  have hr : ∑ x ∈ p.roots.toFinset, p.rootMultiplicity x = p.natDegree := by
    simp only [← count_roots, Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree]
  by_cases h : p.natDegree < d
  · simpa [projectiveRoots, h, Finset.sum_insertNone, projectiveMultiplicity, hr] using
      Nat.sub_add_cancel hd
  · simpa [projectiveRoots, h, Finset.sum_map, projectiveMultiplicity, hr] using
      (show p.natDegree = d by omega)

private theorem sum_projectiveMultiplicity_le {d : ℕ} {p : Polynomial K} [IsAlgClosed K]
    (hp : p ≠ 0) (hd : p.natDegree ≤ d) (T : Finset (Option K)) :
    ∑ x ∈ T, projectiveMultiplicity d p x ≤ d := by
  classical
  calc
    _ = ∑ x ∈ T ∩ projectiveRoots d p, projectiveMultiplicity d p x := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hx hn ↦ ?_
      exact Nat.eq_zero_of_not_pos fun h ↦ hn (Finset.mem_inter.mpr
        ⟨hx, (mem_projectiveRoots hp x).mpr h⟩)
    _ ≤ ∑ x ∈ projectiveRoots d p, projectiveMultiplicity d p x :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = d := sum_projectiveMultiplicity hd

private noncomputable def ramificationWronskian (a b : Polynomial K) : Polynomial K :=
  a.derivative * b - a * b.derivative

private theorem wronskian_sub_C_mul (a b : Polynomial K) (c : K) :
    ramificationWronskian (a - C c * b) b = ramificationWronskian a b := by
  simp only [ramificationWronskian, derivative_sub, derivative_mul, derivative_C, zero_mul,
    zero_add]
  ring

private theorem wronskian_swap (a b : Polynomial K) :
    ramificationWronskian b a = -ramificationWronskian a b := by
  unfold ramificationWronskian
  ring

private theorem wronskian_ne_zero [CharZero K] {a b : Polynomial K}
    (hc : IsCoprime a b) (hd : 0 < max a.natDegree b.natDegree) :
    ramificationWronskian a b ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have ha : a ∣ a.derivative := hc.dvd_of_dvd_mul_right (he ▸ dvd_mul_right a b.derivative)
  have hb : b ∣ b.derivative := hc.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left b a.derivative)
  have ha' := derivative_eq_zero.mp (dvd_derivative_iff.mp ha)
  have hb' := derivative_eq_zero.mp (dvd_derivative_iff.mp hb)
  simp [ha', hb'] at hd

/-- The product rule at a root bounds the loss of multiplicity in that fibre. -/
private theorem root_loss_le_wronskian [CharZero K] (a b : Polynomial K) (x : K)
    (hW : ramificationWronskian a b ≠ 0) :
    a.rootMultiplicity x - 1 ≤ (ramificationWronskian a b).rootMultiplicity x := by
  let q := (X - C x) ^ (a.rootMultiplicity x - 1)
  have h₁ : q ∣ a.derivative := by
    by_cases h : a.derivative = 0
    · simp [h]
    exact (le_rootMultiplicity_iff h).mp
      (rootMultiplicity_sub_one_le_derivative_rootMultiplicity a x)
  have h₂ : q ∣ a := by
    by_cases h : a = 0
    · simp [h]
    exact (le_rootMultiplicity_iff h).mp (Nat.sub_le _ _)
  exact (le_rootMultiplicity_iff hW).mpr
    (dvd_sub (h₁.trans (dvd_mul_right _ _)) (h₂.trans (dvd_mul_right _ _)))

/-- If the second polynomial has positive degree, the Wronskian's degree drops
by at least one from the sum of the two degrees. -/
private theorem wronskian_degree_add [CharZero K] {a b : Polynomial K}
    (hb : 0 < b.natDegree) :
    (ramificationWronskian a b).natDegree ≤ a.natDegree + b.natDegree - 1 := by
  have h₂ := (natDegree_mul_le (p := a) (q := b.derivative)).trans
    (Nat.add_le_add_left (natDegree_derivative_le (p := b)) a.natDegree)
  by_cases ha : a.natDegree = 0
  · simpa [ramificationWronskian, derivative_of_natDegree_zero ha, Nat.add_sub_assoc
      (show 1 ≤ b.natDegree by omega)] using h₂
  have h₁ := (natDegree_mul_le (p := a.derivative) (q := b)).trans
    (Nat.add_le_add_right (natDegree_derivative_le (p := a)) b.natDegree)
  exact (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))

private theorem fibreForm_degree_le (a b : Polynomial K) (s : Option K) :
    (fibreForm a b s).natDegree ≤ max a.natDegree b.natDegree := by
  cases s with
  | none => exact le_max_right _ _
  | some c =>
    exact (natDegree_sub_le _ _).trans (max_le_max_left _ (natDegree_C_mul_le _ _))

private noncomputable def ratioValue (u v : K) : Option K := by
  classical
  exact if v = 0 then none else some (u / v)

private theorem ratioValue_eq_iff {u v : K} (h : u ≠ 0 ∨ v ≠ 0) (s : Option K) :
    ratioValue u v = s ↔ s.elim v (fun c ↦ u - c * v) = 0 := by
  classical
  cases s with
  | none => by_cases hv : v = 0 <;> simp [ratioValue, hv]
  | some c =>
    by_cases hv : v = 0
    · simp [ratioValue, hv, h.resolve_right (not_not_intro hv)]
    · simp [ratioValue, hv, div_eq_iff hv, sub_eq_zero]

/-- The rational map on the affine chart and at the point at infinity. -/
private noncomputable def lineValue (a b : Polynomial K) : Option K → Option K
  | none => let d := max a.natDegree b.natDegree; ratioValue (a.coeff d) (b.coeff d)
  | some x => ratioValue (a.eval x) (b.eval x)

private theorem eval_ne_zero_or_of_coprime {a b : Polynomial K} (hc : IsCoprime a b) (x : K) :
    a.eval x ≠ 0 ∨ b.eval x ≠ 0 := by
  by_contra! h
  obtain ⟨u, v, huv⟩ := hc
  have he := congrArg (eval x) huv
  simp [eval_add, eval_mul, h.1, h.2] at he

private theorem mem_fibre_roots_iff {a b : Polynomial K} (hc : IsCoprime a b)
    (hd : 0 < max a.natDegree b.natDegree) {s : Option K} (hs : fibreForm a b s ≠ 0)
    (x : Option K) :
    x ∈ projectiveRoots (max a.natDegree b.natDegree) (fibreForm a b s) ↔ lineValue a b x = s := by
  rw [mem_projectiveRoots hs]
  cases x with
  | some x =>
    rw [lineValue, ratioValue_eq_iff (eval_ne_zero_or_of_coprime hc x)]
    change 0 < (fibreForm a b s).rootMultiplicity x ↔ _
    rw [rootMultiplicity_pos hs]
    cases s <;> simp [fibreForm, IsRoot]
  | none =>
    let d := max a.natDegree b.natDegree
    have hab : a.coeff d ≠ 0 ∨ b.coeff d ≠ 0 := by
      rcases le_total a.natDegree b.natDegree with h | h
      · right
        rw [show d = b.natDegree from max_eq_right h]
        exact leadingCoeff_ne_zero.mpr (by
          have hb : 0 < b.natDegree := (max_eq_right h) ▸ hd
          intro e
          simp [e] at hb)
      · left
        rw [show d = a.natDegree from max_eq_left h]
        exact leadingCoeff_ne_zero.mpr (by
          have ha : 0 < a.natDegree := (max_eq_left h) ▸ hd
          intro e
          simp [e] at ha)
    rw [lineValue, ratioValue_eq_iff hab]
    have he : s.elim (b.coeff d) (fun c ↦ a.coeff d - c * b.coeff d) =
        (fibreForm a b s).coeff d := by
      cases s <;> simp [fibreForm, coeff_sub, coeff_C_mul]
    rw [he]
    change 0 < d - (fibreForm a b s).natDegree ↔ _
    refine ⟨fun h ↦ coeff_eq_zero_of_natDegree_lt (by omega), fun h ↦ ?_⟩
    have := natDegree_le_pred (fibreForm_degree_le a b s) h
    omega

/-- When the fibre contains infinity, its leading coefficients cancel; the same
cancellation accounts for its multiplicity at infinity in the Wronskian. -/
private theorem wronskian_degree_at_infinity [CharZero K] {a b : Polynomial K}
    {s : Option K} (h : (fibreForm a b s).natDegree < max a.natDegree b.natDegree) :
    (ramificationWronskian a b).natDegree ≤
      (fibreForm a b s).natDegree + max a.natDegree b.natDegree - 1 := by
  cases s with
  | none =>
    change b.natDegree < max a.natDegree b.natDegree at h
    have ha : b.natDegree < a.natDegree := by omega
    have he := wronskian_degree_add (a := b) (b := a) (by omega)
    simpa [fibreForm, wronskian_swap b a, max_eq_left ha.le] using he
  | some c =>
    change (a - C c * b).natDegree < max a.natDegree b.natDegree at h
    have hab : a.natDegree ≤ b.natDegree := by
      by_contra! hn
      have := natDegree_sub_eq_left_of_natDegree_lt
        ((natDegree_C_mul_le c b).trans_lt hn)
      omega
    simpa [fibreForm, wronskian_sub_C_mul, max_eq_right hab] using
      wronskian_degree_add (a := a - C c * b) (b := b) (by omega)

private theorem polynomial_fibre_bound [IsAlgClosed K] [CharZero K] {a b : Polynomial K}
    (hc : IsCoprime a b) (hd : 0 < max a.natDegree b.natDegree)
    (hf : ∀ s, fibreForm a b s ≠ 0) (S : Finset (Option K)) :
    ∃ U : Finset (Option K), (∀ x, x ∈ U ↔ lineValue a b x ∈ S) ∧
      ((max a.natDegree b.natDegree : ℕ) : ℤ) * ((S.card : ℤ) - 2) ≤ (U.card : ℤ) - 2 := by
  classical
  let d := max a.natDegree b.natDegree
  let W := ramificationWronskian a b
  let T (s : Option K) := projectiveRoots d (fibreForm a b s)
  have hT (s x) : x ∈ T s ↔ lineValue a b x = s := mem_fibre_roots_iff hc hd (hf s) x
  have hdisj : (S : Set (Option K)).PairwiseDisjoint T := by
    intro s _ r _ hne
    exact Finset.disjoint_left.mpr fun {x} h₁ h₂ ↦
      hne (((hT s x).mp h₁).symm.trans ((hT r x).mp h₂))
  let U := S.biUnion T
  refine ⟨U, ?_, ?_⟩
  · intro x
    simp [U, hT]
  have hW : W ≠ 0 := wronskian_ne_zero hc hd
  have hWinf {s} (h : none ∈ T s) : W.natDegree ≤ (fibreForm a b s).natDegree + d - 1 :=
    wronskian_degree_at_infinity (Nat.sub_pos_iff_lt.mp
      ((mem_projectiveRoots (hf s) none).mp h))
  have hdeg : W.natDegree ≤ 2 * d - 2 := by
    have hm := (hT (lineValue a b none) none).mpr rfl
    have h₁ := hWinf hm
    have h₂ := Nat.sub_pos_iff_lt.mp ((mem_projectiveRoots (hf _) none).mp hm)
    change 0 < d at hd
    omega
  let loss (s : Option K) (x : Option K) := projectiveMultiplicity d (fibreForm a b s) x - 1
  have hpoint (s x) (hx : x ∈ T s) : loss s x ≤ projectiveMultiplicity (2 * d - 2) W x := by
    cases x with
    | none =>
      have h₁ := hWinf hx
      have h₂ := Nat.sub_pos_iff_lt.mp ((mem_projectiveRoots (hf s) none).mp hx)
      change d - (fibreForm a b s).natDegree - 1 ≤ 2 * d - 2 - W.natDegree
      omega
    | some x =>
      change (fibreForm a b s).rootMultiplicity x - 1 ≤ W.rootMultiplicity x
      cases s with
      | none =>
        have he : ramificationWronskian b a = -W := wronskian_swap a b
        have hn : (X - C x) ^ (b.rootMultiplicity x - 1) ∣ -W :=
          (le_rootMultiplicity_iff (neg_ne_zero.mpr hW)).mp
            (he ▸ root_loss_le_wronskian b a x (he.symm ▸ neg_ne_zero.mpr hW))
        exact (le_rootMultiplicity_iff hW).mpr (by simpa [fibreForm] using hn)
      | some c =>
        simpa [fibreForm, wronskian_sub_C_mul, W] using
          root_loss_le_wronskian (a - C c * b) b x (by rwa [wronskian_sub_C_mul])
  have hsum : (∑ s ∈ S, ∑ x ∈ T s, loss s x) ≤ 2 * d - 2 := by
    calc
      _ ≤ ∑ s ∈ S, ∑ x ∈ T s, projectiveMultiplicity (2 * d - 2) W x :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum (hpoint s)
      _ = ∑ x ∈ U, projectiveMultiplicity (2 * d - 2) W x := (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := sum_projectiveMultiplicity_le hW hdeg U
  have hsize (s : Option K) : (∑ x ∈ T s, loss s x) + (T s).card = d := calc
    _ = ∑ x ∈ T s, (loss s x + 1) := by simp [Finset.sum_add_distrib]
    _ = ∑ x ∈ T s, projectiveMultiplicity d (fibreForm a b s) x :=
      Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel ((mem_projectiveRoots (hf s) x).mp hx)
    _ = d := sum_projectiveMultiplicity (fibreForm_degree_le a b s)
  have htotal : (∑ s ∈ S, ∑ x ∈ T s, loss s x) + U.card = S.card * d := by
    rw [Finset.card_biUnion hdisj, ← Finset.sum_add_distrib]
    simp [hsize]
  change (d : ℤ) * ((S.card : ℤ) - 2) ≤ _
  have hd' : 0 < d := hd
  have hsum' : ((∑ s ∈ S, ∑ x ∈ T s, loss s x : ℕ) : ℤ) ≤ 2 * (d : ℤ) - 2 := by
    have hh := Int.ofNat_le.mpr hsum
    rw [Nat.cast_sub (show 2 ≤ 2 * d by omega), Nat.cast_mul] at hh
    exact hh
  have ht' : ((∑ s ∈ S, ∑ x ∈ T s, loss s x : ℕ) : ℤ) + U.card =
      (S.card : ℤ) * d := by exact_mod_cast htotal
  rw [mul_sub, mul_comm (d : ℤ) (S.card : ℤ), mul_comm (d : ℤ) 2]
  omega

end PolynomialFibres

section ParameterBridge

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem reduced_fraction {t w : F} (he : Function.Injective (aeval t : K[X] →ₐ[K] F))
    (hgen : K⟮t⟯ = ⊤) (hw : Nonconstant K w) :
    ∃ a b : K[X], b ≠ 0 ∧ IsCoprime a b ∧ w = aeval t a / aeval t b := by
  have hn : w ≠ 0 := fun h ↦ hw ⟨0, by simp [h]⟩
  have hm : w ∈ K⟮t⟯ := by rw [hgen]; trivial
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff K w).mp hm
  have hq : q ≠ 0 := by intro h; apply hn; simp [hpq, h]
  classical
  let _ := EuclideanDomain.gcdMonoid K[X]
  let g := GCDMonoid.gcd p q
  have hg : g ≠ 0 := fun h ↦ hq (by simpa [g, h] using (gcd_dvd_right p q : g ∣ q))
  have hge : aeval t g ≠ 0 := fun e ↦ hg (he (by simpa using e))
  have hp' : g * (p / g) = p := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left p q)
  have hq' : g * (q / g) = q := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right p q)
  refine ⟨p / g, q / g, ?_, isCoprime_div_gcd_div_gcd hq, ?_⟩
  · intro h
    apply hq
    rw [← hq', h, mul_zero]
  · conv_lhs => rw [hpq, ← hp', ← hq', map_mul, map_mul, mul_div_mul_left _ _ hge]

/-- On the parameter line the pole divisor is the divisor of the homogenized
reduced denominator, and residues agree with the polynomial model of the map. -/
private theorem fraction_on_parameter [IsAlgClosed K] {t w : F} {a b : K[X]}
    (e : Place K F ≃ Option K) (he : ∀ P, e P = P.value t)
    (ho : ∀ (P : Place K F) (p : K[X]), p ≠ 0 →
      P.ord (aeval t p) = (P.value t).elim (-(p.natDegree : ℤ)) (fun x ↦ p.rootMultiplicity x))
    (hinj : Function.Injective (aeval t : K[X] →ₐ[K] F))
    (hc : IsCoprime a b) (hf : ∀ s, fibreForm a b s ≠ 0)
    (hd : 0 < max a.natDegree b.natDegree) (hw : Nonconstant K w)
    (hw' : w = aeval t a / aeval t b) :
    fdeg (k := K) w = max a.natDegree b.natDegree ∧
      ∀ P : Place K F, P.value w = lineValue a b (e P) := by
  classical
  let d := max a.natDegree b.natDegree
  let m (s : Option K) (P : Place K F) := projectiveMultiplicity d (fibreForm a b s) (e P)
  have hm (s : Option K) (P : Place K F) : 0 < m s P ↔ lineValue a b (e P) = s :=
    (mem_projectiveRoots (hf s) _).symm.trans (mem_fibre_roots_iff hc hd (hf s) _)
  have hne {p : K[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h ↦ hp (hinj (by simpa using h))
  have hfraction (c : K) : w - algebraMap K F c =
      aeval t (fibreForm a b (some c)) / aeval t b := by
    have hb : b ≠ 0 := hf none
    rw [hw', fibreForm, map_sub, map_mul, aeval_C, sub_div, mul_div_cancel_right₀ _ (hne hb)]
  have hdiff (P : Place K F) (c : K) :
      P.ord (w - algebraMap K F c) = (m (some c) P : ℤ) - m none P := by
    let p := fibreForm a b (some c)
    have hp : p ≠ 0 := hf (some c)
    have hb : b ≠ 0 := hf none
    rw [hfraction]
    have h := P.ord_mul (div_ne_zero (hne hp) (hne hb)) (hne hb)
    rw [div_mul_cancel₀ _ (hne hb), ho P p hp, ho P b hb] at h
    rw [← he P] at h
    change P.ord (aeval t p / aeval t b) = _
    cases hP : e P with
    | none =>
      simp only [hP, Option.elim_none] at h
      simp only [m, hP, projectiveMultiplicity, fibreForm]
      change P.ord (aeval t p / aeval t b) = ((d - p.natDegree : ℕ) : ℤ) - (d - b.natDegree : ℕ)
      have hpdeg : p.natDegree ≤ d := fibreForm_degree_le a b (some c)
      have hbdeg : b.natDegree ≤ d := le_max_right _ _
      rw [Nat.cast_sub hpdeg, Nat.cast_sub hbdeg]
      omega
    | some x =>
      simp only [hP, Option.elim_some] at h
      simp only [m, hP, projectiveMultiplicity]
      change P.ord (aeval t p / aeval t b) = (p.rootMultiplicity x : ℤ) - b.rootMultiplicity x
      omega
  have hdisj (P : Place K F) (c : K) : m (some c) P = 0 ∨ m none P = 0 := by
    by_cases hh : 0 < m (some c) P
    · right
      exact Nat.eq_zero_of_not_pos fun hh' ↦ Option.some_ne_none c
        (((hm (some c) P).mp hh).symm.trans ((hm none P).mp hh'))
    · exact Or.inl (Nat.eq_zero_of_not_pos hh)
  have hord (P : Place K F) : P.ord w = (m (some 0) P : ℤ) - m none P := by
    simpa only [map_zero, sub_zero] using hdiff P 0
  have hpole (P : Place K F) : max (-P.ord w) 0 = (m none P : ℤ) := by
    rw [hord]
    rcases hdisj P 0 with h | h <;> simp [h]
  have hpos (P : Place K F) (c : K) :
      0 < P.ord (w - algebraMap K F c) ↔ lineValue a b (e P) = some c := by
    rw [← hm, hdiff]
    rcases hdisj P c with h | h <;> omega
  have hval (P : Place K F) : P.value w = lineValue a b (e P) := by
    by_cases hreg : 0 ≤ P.ord w
    · rw [Place.value, ite_eq_left hreg]
      have hv (c : K) : P.Van (w - algebraMap K F c) ↔ lineValue a b (e P) = some c := by
        simp only [Place.Van, sub_eq_zero, show ∀ c : K, w ≠ algebraMap K F c from
          fun c h ↦ hw ⟨c, h.symm⟩, false_or, hpos]
      have hx : lineValue a b (e P) ≠ none := by
        intro h
        have hh := (hm none P).mpr h
        have hz : (m none P : ℤ) = 0 := (hpole P).symm.trans (max_eq_right (by omega))
        omega
      obtain ⟨c, hc'⟩ := Option.ne_none_iff_exists'.mp hx
      have hh : ∃ c : K, P.Van (w - algebraMap K F c) := ⟨c, (hv c).mpr hc'⟩
      unfold Place.res
      rw [ite_eq_left hreg]
      exact ((hv _).mp (Classical.epsilon_spec hh)).symm
    · rw [Place.value, ite_eq_right hreg, eq_comm, ← hm]
      rw [← Nat.cast_pos (α := ℤ), ← hpole P]
      omega
  refine ⟨?_, hval⟩
  let R (s : Option K) := (projectiveRoots d (fibreForm a b s)).map e.symm.toEmbedding
  have hR (s : Option K) (P : Place K F) : P ∈ R s ↔ 0 < m s P := by
    simpa only [R, Finset.mem_map_equiv, Equiv.symm_symm] using
      (mem_projectiveRoots (hf s) (e P))
  have hsupport (P : Place K F) (h : P.ord w ≠ 0) : P ∈ R (some 0) ∪ R none := by
    rw [Finset.mem_union, hR, hR]
    rw [hord] at h
    omega
  let D : Divisor K F := Finsupp.onFinset _ (fun P ↦ P.ord w) hsupport
  have hD (P : Place K F) : divs (k := K) w P = P.ord w :=
    Classical.epsilon_spec (p := fun D : Divisor K F ↦ ∀ P, D P = P.ord w)
      ⟨D, fun _ ↦ Finsupp.onFinset_apply⟩ P
  have hs (P : Place K F) (h : (m none P : ℤ) ≠ 0) : P ∈ R none := by
    rw [hR]
    omega
  have hdiv : poles (k := K) w = Finsupp.onFinset _ (fun P ↦ (m none P : ℤ)) hs := by
    ext P
    rw [Finsupp.onFinset_apply, poles, Finsupp.sup_apply, Finsupp.neg_apply, hD]
    exact hpole P
  have hsum := sum_projectiveMultiplicity (p := b) (le_max_right a.natDegree b.natDegree)
  rw [fdeg, hdiv, deg, Finsupp.liftAddHom_apply, Finsupp.onFinset_sum hs (by simp)]
  simp only [AddMonoidHom.id_apply, R, m, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.apply_symm_apply, fibreForm]
  rw [← Nat.cast_sum, hsum, Int.toNat_natCast]

end ParameterBridge

/-- For a rational map of projective lines of degree `d`, the loss of distinct points
in any collection of fibres is at most `2*d - 2`, including the fibre at infinity. -/
theorem marked_fiber_bound {K F : Type*}
    [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (t w : F) (ht : Nonconstant K t) (hgen : K⟮t⟯ = ⊤) (hw : Nonconstant K w)
    (S : Set (Option K)) (hS : S.Finite) :
    (fdeg (k := K) w : ℤ) * ((S.ncard : ℤ) - 2) ≤
      (({P : Place K F | P.value w ∈ S}.ncard : ℕ) : ℤ) - 2 := by
  classical
  have ht' : Transcendental K t := by
    rwa [Transcendental, ← mem_algebraicClosure_iff,
      (algebraicClosure K F).eq_bot_of_isAlgClosed_of_isAlgebraic]
  have hinj := transcendental_iff_injective.mp ht'
  obtain ⟨a, b, hb, hc, hw'⟩ := reduced_fraction hinj hgen hw
  have hf (s : Option K) : fibreForm a b s ≠ 0 := by
    cases s with
    | none => exact hb
    | some c =>
      intro h
      apply hw
      refine ⟨c, ?_⟩
      rw [hw', eq_div_iff (fun h ↦ hb (hinj (by simpa using h)))]
      have hh := congrArg (aeval t : K[X] →ₐ[K] F) (sub_eq_zero.mp h)
      simpa only [map_mul, aeval_C] using hh.symm
  have hd : 0 < max a.natDegree b.natDegree := by
    by_contra! h
    have ha' := eq_C_of_natDegree_eq_zero (p := a) (by omega)
    have hb' := eq_C_of_natDegree_eq_zero (p := b) (by omega)
    apply hw
    refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
    rw [hw']
    conv_rhs => rw [ha', hb']
    simp only [aeval_C, map_div₀]
  obtain ⟨_, hbij, ho⟩ := rational_parameter t ht hgen
  let e := Equiv.ofBijective (fun P : Place K F ↦ P.value t) hbij
  obtain ⟨hdeg, hv⟩ := fraction_on_parameter e (fun _ ↦ rfl) ho hinj hc hf hd hw hw'
  obtain ⟨U, hU, hbound⟩ := polynomial_fibre_bound hc hd hf hS.toFinset
  have hset : {P : Place K F | P.value w ∈ S} = (U.map e.symm.toEmbedding : Set _) := by
    ext P
    change P.value w ∈ S ↔ P ∈ U.map e.symm.toEmbedding
    rw [hv, Finset.mem_map_equiv, Equiv.symm_symm, hU, Set.Finite.mem_toFinset]
  rw [hdeg, Set.ncard_eq_toFinset_card S hS, hset, Set.ncard_coe_finset, Finset.card_map]
  exact hbound

end AbcDConjecture.Plane
