/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Corvaja.Branches
import AbcDConjecture.Corvaja.ChartFractions
import AbcDConjecture.Corvaja.DoubleChart
import AbcDConjecture.Corvaja.RealizeChart
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.Tactic.Ring

/-! # Specializing a nonconstant solution from a low-genus complex source -/

namespace AbcDConjecture.Corvaja

open Vojta.Unbounded.Four
open Transcendence (qbar)
open Polynomial
open scoped IntermediateField

private noncomputable def chartEval {R E : Type*} [CommRing R] [CommRing E]
    {B : R} (f : R →+* E) (s : E) (hs : s ^ 2 = f B) : QuadraticAlgebra R B 0 →+* E where
  toFun z := f z.re + f z.im * s
  map_zero' := by simp
  map_one' := by
    change f 1 + f 0 * s = 1
    simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
      zero_mul, add_zero, ← hs]
    ring

private lemma chartEval_inj {R k F : Type*} [CommRing R] [Field k] [Field F] [Algebra k F]
    {B : R[X]} (f : R →+* k) (hf : Function.Injective f) {t s : F}
    (ht : Transcendental k t) (hs : s ∉ k⟮t⟯)
    (hr : s ^ 2 = (Polynomial.aeval t : k[X] →ₐ[k] F) (B.map f)) :
    Function.Injective (chartEval ((Polynomial.aeval t).toRingHom.comp (Polynomial.mapRingHom f))
      s hr) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change Polynomial.aeval t (x.re.map f) + Polynomial.aeval t (x.im.map f) * s = 0 at hx
  obtain ⟨h₁, h₂⟩ := (chart_eq_zero_iff ht hs _ _).mp hx
  apply QuadraticAlgebra.ext
  · exact (Polynomial.map_injective f hf) (h₁.trans (map_zero (Polynomial.mapRingHom f)).symm)
  · exact (Polynomial.map_injective f hf) (h₂.trans (map_zero (Polynomial.mapRingHom f)).symm)

private lemma exists_spec {R : Type*} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] : Nonempty (R →ₐ[ℚ] qbar) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  let : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[ℚ] qbar).comp (Ideal.Quotient.mkₐ ℚ m)⟩

private lemma map_rat_aeval {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    {n : ℕ} (f : R →+* S) (x : Fin n → R) (p : MvPolynomial (Fin n) ℚ) :
    f (MvPolynomial.aeval x p) = MvPolynomial.aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  have h : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (fun q ↦ f.map_rat_algebraMap q)
  rw [h]
  rfl

private lemma map_branch {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : ℕ) (a b : R) : (branchPolynomial g a b).map f = branchPolynomial g (f a) (f b) := by
  unfold branchPolynomial
  split <;> simp

private def Mark := ℕ ⊕ (ℕ × ℕ)

private def markValue {R : Type*} [CommRing R] (p q d : R[X]) : Mark → R
  | .inl i => q.coeff i
  | .inr (i, l) => p.coeff i * d.coeff l - p.coeff l * d.coeff i

private lemma map_mark {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p q d : R[X]) (i : Mark) :
    markValue (p.map f) (q.map f) (d.map f) i = f (markValue p q d i) := by
  rcases i with i | ⟨i, l⟩ <;> simp [markValue, coeff_map]

private lemma mark_exists {k F : Type*} [Field k] [Field F] [Algebra k F] {t s : F}
    {p q d : k[X]} (hd : d ≠ 0) (ht : Transcendental k t)
    (h : Nonconstant k ((aeval t p + aeval t q * s) / aeval t d)) :
    ∃ i, markValue p q d i ≠ 0 := by
  by_contra! hn
  have hq : q = 0 := Polynomial.ext fun i ↦ by simpa [markValue] using hn (.inl i)
  let l := d.natDegree
  have hl : d.coeff l ≠ 0 := leadingCoeff_ne_zero.mpr hd
  let c := p.coeff l / d.coeff l
  have hp : p = C c * d := by
    ext i
    rw [coeff_C_mul, show c * d.coeff i = (p.coeff l * d.coeff i) / d.coeff l by
      dsimp [c]; rw [div_mul_eq_mul_div]]
    exact (eq_div_iff hl).2 (sub_eq_zero.mp (hn (.inr (i, l))))
  have hdt : aeval t d ≠ 0 :=
    fun e ↦ hd ((transcendental_iff_injective.mp ht) (e.trans (map_zero _).symm))
  exact h ⟨c, by rw [hq, hp]; simp [hdt]⟩

private lemma mark_nonconstant {k F : Type*} [Field k] [Field F] [Algebra k F] {t s : F}
    {p q d : k[X]} (hd : d ≠ 0) (ht : Transcendental k t) (hs : s ∉ k⟮t⟯)
    {i : Mark} (hi : markValue p q d i ≠ 0) :
    Nonconstant k ((aeval t p + aeval t q * s) / aeval t d) := by
  have hdt : aeval t d ≠ 0 :=
    fun e ↦ hd ((transcendental_iff_injective.mp ht) (e.trans (map_zero _).symm))
  rintro ⟨c, hc⟩
  have hzero : aeval t (p - C c * d) + aeval t q * s = 0 := by
    have hmul := (div_eq_iff hdt).mp hc.symm
    simp only [map_sub, map_mul, aeval_C]
    linear_combination hmul
  obtain ⟨hp, hq⟩ := (chart_eq_zero_iff ht hs _ _).mp hzero
  rw [sub_eq_zero.mp hp, hq] at hi
  rcases i with i | ⟨i, l⟩
  · exact hi (by simp [markValue])
  · apply hi
    simp only [markValue, coeff_C_mul]
    ring

private lemma aeval_ne_of_transcendental {k E : Type*} [Field k] [Field E] [Algebra k E]
    {t : E} (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 :=
  fun h ↦ hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

private lemma spec_ne {k : Type*} [Field k] [Algebra ℚ k] {R : Subalgebra ℚ k}
    (φ : R →+* qbar) {x : R} (hx : (x : k) ≠ 0) (hi : ((x : k)⁻¹) ∈ R) : φ x ≠ 0 := by
  let y : R := ⟨(x : k)⁻¹, hi⟩
  have h : x * y = 1 := Subtype.ext (mul_inv_cancel₀ hx)
  intro e
  have := congrArg φ h
  simp [e] at this

private lemma lift_chart {A E : Type*} [CommRing A] [Field E] {D : A} (f : A →+* E)
    (hD : f D ≠ 0) : ∃ φ : Localization.Away D →+* E,
      (∀ x, φ (algebraMap A (Localization.Away D) x) = f x) ∧
      (Function.Injective f → Function.Injective φ) := by
  let h := isUnit_iff_ne_zero.mpr hD
  let φ : Localization.Away D →+* E := IsLocalization.Away.lift D h
  have hφ (x) : φ (algebraMap A (Localization.Away D) x) = f x :=
    IsLocalization.Away.lift_eq D h x
  refine ⟨φ, hφ, fun inj ↦ (IsLocalization.injective_iff_map_algebraMap_eq
    (M := Submonoid.powers D) φ).mpr ?_⟩
  intro x y
  rw [hφ, hφ]
  exact ⟨fun e ↦ by simpa only [hφ] using congrArg φ e, fun e ↦ congrArg _ (inj e)⟩

private lemma map_fraction {A L E : Type*} [CommRing A] [CommRing L] [Algebra A L] [Field E]
    (f : A →+* E) (φ : L →+* E) (hφ : ∀ x, φ (algebraMap A L x) = f x)
    (num den : A) (u : Lˣ) (hu : (u : L) = algebraMap A L den) :
    φ (algebraMap A L num * (↑u⁻¹ : L)) = f num / f den := by
  rw [map_mul, hφ, div_eq_mul_inv, ← hφ den, ← hu]
  congr 1
  exact (Units.coe_map_inv φ.toMonoidHom u).symm.trans (Units.val_inv_eq_inv_val _)

private lemma eval_fractions {R K H I : Type*} [CommRing R] [Field K] [Field H] [Algebra K H]
    (f : R →+* K) {T Y : H} {B D : R[X]} (p q d : I → R[X])
    (h : Y ^ 2 = aeval T (B.map f)) (hD : aeval T (D.map f) ≠ 0) :
    let A := QuadraticAlgebra R[X] B 0
    let c : R[X] →+* A := algebraMap R[X] A
    let Z := Localization.Away (c D)
    let z : A →+* Z := algebraMap A Z
    ∀ (u : I → Zˣ) (_ : ∀ i, (u i : Z) = z (c (d i))), ∃ φ : Z →+* H,
      (∀ i, φ (z (QuadraticAlgebra.mk (p i) (q i)) * (↑(u i)⁻¹ : Z)) =
        (aeval T ((p i).map f) + aeval T ((q i).map f) * Y) / aeval T ((d i).map f)) ∧
      (Function.Injective f → Transcendental K T → Y ∉ K⟮T⟯ → Function.Injective φ) := by
  intro A c Z z u hu
  let F₀ : A →+* H := chartEval ((aeval T).toRingHom.comp (Polynomial.mapRingHom f)) Y h
  have hden (r : R[X]) : F₀ (c r) = aeval T (r.map f) := by
    change aeval T (r.map f) + aeval T ((0 : R[X]).map f) * Y = _
    simp
  obtain ⟨φ, hφ, hinj⟩ := lift_chart F₀ (D := c D) (by rwa [hden])
  refine ⟨φ, fun i ↦ ?_, fun hf ht hn ↦ hinj (chartEval_inj f hf ht hn h)⟩
  rw [map_fraction F₀ φ hφ _ _ (u i) (hu i), hden]
  rfl

private lemma transfer_tests {Z F E : Type*} [CommRing Z] [Field F] [Field E]
    [Algebra ℚ Z] [Algebra ℚ F] [Algebra ℚ E] {n : ℕ}
    {eqs neqs : Finset (MvPolynomial (Fin n) ℚ)} (src : Z →+* F) (tgt : Z →+* E)
    (V : Fin n → Z) (invV : ↥neqs → Z) {w : Fin n → F} (hw : (src ∘ V) = w)
    (hinj : Function.Injective src) (hinv : ∀ P, src (invV P) = (MvPolynomial.aeval w P.1)⁻¹)
    (heq : ∀ P ∈ eqs, MvPolynomial.aeval w P = 0)
    (hne : ∀ P ∈ neqs, MvPolynomial.aeval w P ≠ 0) :
    (∀ P ∈ eqs, MvPolynomial.aeval (tgt ∘ V) P = 0) ∧
    (∀ P ∈ neqs, MvPolynomial.aeval (tgt ∘ V) P ≠ 0) := by
  constructor
  · intro P hP
    have h : MvPolynomial.aeval V P = 0 := hinj (by
      rw [map_rat_aeval, hw, heq P hP, map_zero])
    simpa only [map_rat_aeval, map_zero] using congrArg tgt h
  · intro P hP
    have h : MvPolynomial.aeval V P * invV ⟨P, hP⟩ = 1 := hinj (by
      rw [map_mul, map_rat_aeval, hw, hinv, map_one]
      exact mul_inv_cancel₀ (hne P hP))
    intro e
    have := congrArg tgt h
    simp only [map_mul, map_rat_aeval, map_one, e, zero_mul, zero_ne_one] at this

private inductive CoefficientModel {k I : Type*} [Field k] [Algebra ℚ k] [Fintype I]
    (p q d : I → k[X]) (g : ℕ) (a b : k) (j : I) (mark : Mark) : Prop where
  | mk (R : Subalgebra ℚ k) (a₀ b₀ : R) (p₀ q₀ d₀ : I → R[X]) (β : R →ₐ[ℚ] qbar)
      (ha : (a₀ : k) = a) (hb : (b₀ : k) = b)
      (hp : ∀ i, (p₀ i).map R.toSubring.subtype = p i)
      (hq : ∀ i, (q₀ i).map R.toSubring.subtype = q i)
      (hd : ∀ i, (d₀ i).map R.toSubring.subtype = d i)
      (denominators : (∏ i, d₀ i : R[X]).map β.toRingHom ≠ 0)
      (admissible : g = 0 ∨ g = 1 ∧ 4 * (β a₀) ^ 3 + 27 * (β b₀) ^ 2 ≠ 0)
      (marked : markValue ((p₀ j).map β.toRingHom) ((q₀ j).map β.toRingHom)
        ((d₀ j).map β.toRingHom) mark ≠ 0)

private lemma coefficient_model {k I : Type*} [Field k] [Algebra ℚ k] [Fintype I]
    (p q d : I → k[X]) (g : ℕ) (a b : k) (j : I) {mark : Mark}
    (hD : (∏ i, d i : k[X]) ≠ 0) (hm : markValue (p j) (q j) (d j) mark ≠ 0)
    (hadm : g = 0 ∨ g = 1 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    CoefficientModel p q d g a b j mark := by
  classical
  let D : k[X] := ∏ i, d i
  let discr := 4 * a ^ 3 + 27 * b ^ 2
  let used : Finset k := Finset.univ.biUnion (fun i ↦ (p i).coeffs ∪ (q i).coeffs ∪ (d i).coeffs)
  let keep := markValue (p j) (q j) (d j) mark
  let S : Finset k := insert a (insert b (insert D.leadingCoeff⁻¹
    (insert keep⁻¹ (insert discr⁻¹ used))))
  let R := Algebra.adjoin ℚ (S : Set k)
  let : Algebra.FiniteType ℚ R := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  let ι : R →+* k := R.toSubring.subtype
  have memR {z : k} (hz : z ∈ S) : z ∈ R := Algebra.subset_adjoin hz
  let a₀ : R := ⟨a, memR (Finset.mem_insert_self _ _)⟩
  let b₀ : R := ⟨b, memR (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
  have invDmem : D.leadingCoeff⁻¹ ∈ R := memR
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have invKeepmem : keep⁻¹ ∈ R := memR
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self _ _))))
  have invDiscrmem : discr⁻¹ ∈ R := memR
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
  have coeffsR (i : I) {z : k} (hz : z ∈ (p i).coeffs ∪ (q i).coeffs ∪ (d i).coeffs) : z ∈ R :=
    memR (by
      simp only [S, used, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hz⟩)))))
  let p₀ (i : I) : R[X] := (p i).toSubring R.toSubring
    (fun _ h ↦ coeffsR i (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  let q₀ (i : I) : R[X] := (q i).toSubring R.toSubring
    (fun _ h ↦ coeffsR i (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  let d₀ (i : I) : R[X] := (d i).toSubring R.toSubring
    (fun _ h ↦ coeffsR i (Finset.mem_union_right _ h))
  have hp₀ (i) : (p₀ i).map ι = p i := map_toSubring (p i) R.toSubring _
  have hq₀ (i) : (q₀ i).map ι = q i := map_toSubring (q i) R.toSubring _
  have hd₀ (i) : (d₀ i).map ι = d i := map_toSubring (d i) R.toSubring _
  let D₀ : R[X] := ∏ i, d₀ i
  have hD₀ : D₀.map ι = D := by
    change Polynomial.mapRingHom ι (∏ i, d₀ i) = D
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ ↦ hd₀ i)
  obtain ⟨β⟩ := (exists_spec : Nonempty (R →ₐ[ℚ] qbar))
  refine ⟨R, a₀, b₀, p₀, q₀, d₀, β, rfl, rfl, hp₀, hq₀, hd₀, ?_, ?_, ?_⟩
  · change D₀.map β.toRingHom ≠ 0
    let l := D.natDegree
    have hc : ((D₀.coeff l : R) : k) = D.leadingCoeff := calc
      _ = (D₀.map ι).coeff l := (coeff_map ι l).symm
      _ = D.leadingCoeff := by rw [hD₀]; rfl
    have hβ := spec_ne β.toRingHom (x := D₀.coeff l)
      (by rw [hc]; exact leadingCoeff_ne_zero.mpr hD) (hc.symm ▸ invDmem)
    intro e
    apply hβ
    simpa only [coeff_map, coeff_zero] using congrArg (fun P : qbar[X] ↦ P.coeff l) e
  · rcases hadm with h | ⟨h, hd⟩
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      let discr₀ : R := 4 * a₀ ^ 3 + 27 * b₀ ^ 2
      have e : (discr₀ : k) = discr := by
        change ι discr₀ = discr
        simp only [discr₀, map_add, map_mul, map_pow, map_ofNat]
        rfl
      have hβ := spec_ne β.toRingHom (x := discr₀) (by rw [e]; exact hd) (e.symm ▸ invDiscrmem)
      change 4 * (β.toRingHom a₀) ^ 3 + 27 * (β.toRingHom b₀) ^ 2 ≠ 0
      simpa only [discr₀, map_add, map_mul, map_pow, map_ofNat] using hβ
  · rw [map_mark]
    have e : (↑(markValue (p₀ j) (q₀ j) (d₀ j) mark) : k) = keep := by
      change ι _ = _
      rw [← map_mark, hp₀, hq₀, hd₀]
    exact spec_ne β.toRingHom (e.symm ▸ hm) (e.symm ▸ invKeepmem)

set_option maxHeartbeats 500000 in
-- Checking the two evaluations of the same localized algebra unfolds several algebra instances.
/-- Finite rational polynomial tests on nonconstant low-genus solutions can be specialized
  along with the functions, not just at a single point of the source. -/
public theorem specialize
    {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [CharZero F]
    [Algebra k F] [IsCurve k F]
    {n : ℕ} (w : Fin n → F) (j : Fin n) (hj : Nonconstant k (w j)) (hg : genus k F ≤ 1)
    (eqs neqs : Finset (MvPolynomial (Fin n) ℚ))
    (heq : ∀ p ∈ eqs, MvPolynomial.aeval w p = 0)
    (hne : ∀ p ∈ neqs, MvPolynomial.aeval w p ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : Algebra qbar L) (_ : IsCurve qbar L)
      (v : Fin n → L),
      genus qbar L = genus k F ∧ Nonconstant qbar (v j) ∧
      (∀ p ∈ eqs, MvPolynomial.aeval v p = 0) ∧ (∀ p ∈ neqs, MvPolynomial.aeval v p ≠ 0) := by
  classical
  let g := genus k F
  obtain ⟨a, b, t, s, hadm, hs, ht, hns, hgen⟩ := double_chart (g := g) rfl hg
  -- Invert each tested inequation already in the source field and carry its inverse too.
  let I := Fin n ⊕ ↥neqs
  let x : I → F := Sum.elim w (fun e ↦ (MvPolynomial.aeval w e.1)⁻¹)
  choose p q d hd hx using fun i : I ↦
    exists_chart_fraction (branchPolynomial g a b) hs ht hns hgen (x i)
  let jI : I := .inl j
  have hj' : Nonconstant k (x jI) := hj
  obtain ⟨mark, hm⟩ := mark_exists (hd jI) ht (hx jI ▸ hj')
  let D : k[X] := ∏ i, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
  obtain ⟨R, a₀, b₀, p₀, q₀, d₀, β, ha₀, hb₀, hp₀, hq₀, hd₀, hβD, hadm', hmark⟩ :=
    coefficient_model p q d g a b jI hD hm hadm
  let ι : R →+* k := R.toSubring.subtype
  have hι : Function.Injective ι := Subtype.val_injective
  let B := branchPolynomial g a₀ b₀
  have hB : B.map ι = branchPolynomial g a b := by
    rw [map_branch]
    exact congrArg₂ (branchPolynomial g) ha₀ hb₀
  let D₀ : R[X] := ∏ i, d₀ i
  have hD₀ : D₀.map ι = D := by
    change Polynomial.mapRingHom ι (∏ i, d₀ i) = D
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ ↦ hd₀ i)
  have hβd (i : I) : (d₀ i).map β.toRingHom ≠ 0 := by
    intro e
    apply hβD
    change Polynomial.mapRingHom β.toRingHom (∏ i, d₀ i) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) e
  obtain ⟨E, eField, eAlg, eCurve, T, Y, hG, hY, hT, hnY⟩ := realize_chart hadm'
  let eChar : CharZero E := charZero_of_injective_algebraMap (algebraMap qbar E).injective
  -- Both chart evaluations factor through the same localized quadratic coefficient algebra.
  let A := QuadraticAlgebra R[X] B 0
  let c : R[X] →+* A := algebraMap R[X] A
  let Z := Localization.Away (c D₀)
  let z : A →+* Z := algebraMap A Z
  let : Algebra ℚ Z := (z.comp (c.comp ((Polynomial.C : R →+* R[X]).comp
    (algebraMap ℚ R)))).toAlgebra
  have unit_d (i : I) : IsUnit (z (c (d₀ i))) :=
    isUnit_of_dvd_unit (map_dvd z (map_dvd c (Finset.dvd_prod_of_mem d₀ (Finset.mem_univ i))))
      (IsLocalization.Away.algebraMap_isUnit (S := Z) (c D₀))
  let u (i : I) := (unit_d i).unit
  let W (i : I) : Z := z (QuadraticAlgebra.mk (p₀ i) (q₀ i)) * (↑(u i)⁻¹ : Z)
  have hu (i : I) : (u i : Z) = z (c (d₀ i)) := (unit_d i).unit_spec
  have hs' : s ^ 2 = aeval t (B.map ι) := by rw [hB]; exact hs
  have hDs : aeval t (D₀.map ι) ≠ 0 := by
    rw [hD₀]
    exact aeval_ne_of_transcendental ht hD
  obtain ⟨src, hsrc, hinj⟩ := eval_fractions ι p₀ q₀ d₀ hs' hDs u hu
  have hsrc' (i : I) : src (W i) = x i := by
    change src (z (QuadraticAlgebra.mk (p₀ i) (q₀ i)) * (↑(u i)⁻¹ : Z)) = _
    rw [hsrc, hp₀, hq₀, hd₀, ← hx]
  have hsrc_inj := hinj hι ht hns
  have hB' : B.map β.toRingHom = branchPolynomial g (β a₀) (β b₀) := map_branch _ _ _ _
  have hY' : Y ^ 2 = aeval T (B.map β.toRingHom) := by rw [hB']; exact hY
  obtain ⟨tgt, htgt, _⟩ := eval_fractions β.toRingHom p₀ q₀ d₀ hY'
    (aeval_ne_of_transcendental hT hβD) u hu
  let V : Fin n → Z := fun i ↦ W (.inl i)
  let v : Fin n → E := tgt ∘ V
  have hsV : (src ∘ V) = w := funext fun i ↦ hsrc' (.inl i)
  have htests := transfer_tests src tgt V (fun P ↦ W (.inr P)) hsV hsrc_inj
    (fun P ↦ hsrc' (.inr P)) heq hne
  refine ⟨E, eField, eChar, eAlg, eCurve, v, hG, ?_, htests.1, htests.2⟩
  change Nonconstant qbar (tgt (z (QuadraticAlgebra.mk (p₀ jI) (q₀ jI)) * (↑(u jI)⁻¹ : Z)))
  rw [htgt]
  exact mark_nonconstant (hβd jI) hT hnY hmark

end AbcDConjecture.Corvaja
