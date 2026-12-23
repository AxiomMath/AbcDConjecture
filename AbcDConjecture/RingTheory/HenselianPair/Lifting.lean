/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.RingTheory.HenselianPair.Etale
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Extension.Presentation.Submersive
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Smooth lifting for Henselian pairs

Points of smooth affine schemes lift across Henselian ideals. The Henselian property persists under
integral extensions and passage to an ideal contained in the radical of the original ideal. EOF
-/

namespace AbcDConjecture.RingTheory.HenselianPair

open Function

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] (I : Ideal A)

section Smooth

open MvPolynomial

variable {ι : Type*}

open Algebra in
private lemma lift_presented [Finite ι] [Algebra A S] [HenselianRing A I]
    (P : PreSubmersivePresentation A S ι ι)
    (f : S →ₐ[A] A ⧸ I) (h : IsUnit (f P.jacobian)) :
    ∃ g : S →ₐ[A] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  let L := Localization.Away P.jacobian
  let Q := PreSubmersivePresentation.comp (.localizationAway L P.jacobian) P
  have hQ : IsUnit Q.jacobian := by
    have u : IsUnit (algebraMap S L P.jacobian) := IsLocalization.Away.algebraMap_isUnit _
    simp [Q, Algebra.smul_def, -isUnit_map_iff, u]
  have : IsStandardSmoothOfRelativeDimension 0 A L :=
    SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨Q, hQ⟩ (Nat.sub_self _)
  have hf (y : Submonoid.powers P.jacobian) : IsUnit (f y) := by
    obtain ⟨_, n, rfl⟩ := y
    change IsUnit (f (P.jacobian ^ n))
    rw [map_pow]
    exact h.pow n
  obtain ⟨g, hg⟩ := etale_lift (S:=L) I (IsLocalization.liftAlgHom hf)
  exact ⟨g.comp (IsScalarTower.toAlgHom A S L),
    fun y => (hg _).trans (IsLocalization.lift_eq hf y)⟩

open Algebra in
private lemma jac [Finite ι] [Algebra A S] (P : PreSubmersivePresentation A S ι ι)
    (f : S →ₐ[A] A ⧸ I)
    (hdiag : ∀ i j, f (aeval P.val (pderiv (P.map i) (P.relation j))) =
      by classical exact (if i = j then 1 else 0)) :
    f P.jacobian = 1 := by
  classical
  let := Fintype.ofFinite ι
  let D : Matrix ι ι (MvPolynomial ι A) := Matrix.of fun i j =>
    pderiv (P.map i) (P.relation j)
  have h : (f.comp (aeval P.val)).mapMatrix D = 1 := by
    ext i j; rw [Matrix.one_apply]; exact hdiag i j
  have he : P.jacobiMatrix = D := by
    ext i j : 1
    exact P.jacobiMatrix_apply _ _
  rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, he]
  change (f.comp (aeval P.val)) D.det = _
  rw [AlgHom.map_det, h, Matrix.det_one]

open Algebra in
private lemma fixed [HenselianRing A I] [Finite ι]
    (H : ι → MvPolynomial ι A) (a : ι → A)
    (ha : ∀ i, a i - aeval a (H i) ∈ I)
    (hd : ∀ i j, aeval a (pderiv i (H j)) = 0) :
    ∃ g : MvPolynomial ι A →ₐ[A] A, (∀ i, g (X i) = g (H i)) ∧
      ∀ p, Ideal.Quotient.mk I (g p) = Ideal.Quotient.mk I (aeval a p) := by
  let v := fun i => X i - H i
  let J := Ideal.span (Set.range v)
  let P := PreSubmersivePresentation.naive (v:=v) id injective_id
  classical
  have hJ : J ≤ Ideal.comap (aeval a) I := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    change aeval a (X i - H i) ∈ I
    rw [map_sub, aeval_X]; exact ha i)
  let f := Ideal.quotientMapₐ (I:=J) I (aeval a) hJ
  have hj : f P.jacobian = 1 := by
    apply jac
    have eq : aeval P.val = Ideal.Quotient.mkₐ A J := by
      ext i
      rw [aeval_X]
      rfl
    intro i j
    rw [eq]
    change Ideal.Quotient.mk I (aeval a (pderiv i (X j - H j))) = _
    rw [map_sub, map_sub, hd]
    by_cases hi : i = j <;> simp [pderiv_X, hi]
  obtain ⟨g, hg⟩ := lift_presented I P f (hj.symm ▸ isUnit_one)
  refine ⟨g.comp (Ideal.Quotient.mkₐ A J), fun i => congrArg g ?_, fun p => hg _⟩
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)

-- Applying 1-D for the Euler field centered at a kills linear terms.
private theorem euler (a : ι → A) :
    ∃ D : Derivation A (MvPolynomial ι A) (MvPolynomial ι A),
      (∀ p, aeval a (D p) = 0) ∧
      ∀ i p, aeval a (pderiv i (D p)) = aeval a (pderiv i p) := by
  let D := mkDerivation A (fun i => X i - C (a i))
  have hz (p) : aeval a (D p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C => simp [D]
    | add => rw [map_add, map_add]; simp only [*, zero_add]
    | mul_X p j ih =>
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, ih]
      simp [D]
  refine ⟨D, hz, fun i p => ?_⟩
  induction p using MvPolynomial.induction_on with
  | C => simp [D]
  | add => simp only [map_add, *]
  | mul_X p j ih =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    simp only [pderiv_mul, map_add, map_mul, hz, ih]
    rw [show D (X j) = _ from mkDerivation_X .., map_sub, pderiv_C, sub_zero]
    ring

private theorem infinitesimal [Algebra A S] [Algebra.FormallySmooth A S]
    (π : MvPolynomial ι A →ₐ[A] S) (hπ : Surjective π) :
    ∃ t : MvPolynomial ι A →ₐ[A] MvPolynomial ι A, (∀ p, π (t p) = π p) ∧
      ∀ p, π p = 0 → t p ∈ RingHom.ker π * RingHom.ker π := by
  obtain ⟨s, hs⟩ := (Algebra.FormallySmooth.iff_split_surjection π hπ).mp inferInstance
  let q := Ideal.Quotient.mkₐ A (RingHom.ker π.toRingHom ^ 2)
  choose v hv using fun i => Ideal.Quotient.mk_surjective (s (π (X i)))
  have eq : q.comp (aeval v) = s.comp π := by
    ext i
    rw [AlgHom.comp_apply, aeval_X]
    exact hv i
  have hq (p) : q (aeval v p) = s (π p) := DFunLike.congr_fun eq p
  refine ⟨aeval v, fun p => ?_, fun p hp => ?_⟩
  · calc
      π (aeval v p) = π.kerSquareLift (q (aeval v p)) := (π.kerSquareLift_mk _).symm
      _ = π.kerSquareLift (s (π p)) := congrArg π.kerSquareLift (hq p)
      _ = π p := DFunLike.congr_fun hs (π p)
  · rw [← pow_two]
    have hz : s (π p) = 0 := by rw [hp, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((hq p).trans hz)

private theorem correct
    (J : Ideal (MvPolynomial ι A)) (g : MvPolynomial ι A →ₐ[A] A)
    (hle : J.map g ≤ I)
    (t : MvPolynomial ι A →ₐ[A] MvPolynomial ι A)
    (ht : ∀ p, t p - p ∈ J) (ht' : ∀ p ∈ J, t p ∈ J * J)
    (D : Derivation A (MvPolynomial ι A) (MvPolynomial ι A))
    (hz : ∀ p, g (D p) ∈ I)
    (he : ∀ i, g (X i) = g (t (X i) - D (t (X i)))) :
    J.map g ≤ I * J.map g := by
  let K := I * J.map g
  have err (p) : g (t p) - g p - g (D (t p)) ∈ K := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show t (C a) = _ from t.commutes a, D.map_algebraMap, map_zero]
      change g (C a) - _ - _ ∈ _
      simp
    | add p q ih jh =>
      simpa only [map_add, add_sub_add_comm] using (add_mem ih jh)
    | mul_X p i ih =>
      rw [map_mul t, D.leibniz, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul]
      convert K.sub_mem (K.mul_mem_left (g (t (X i))) ih)
        (Ideal.mul_mem_mul (hz (t (X i))) (Ideal.mem_map_of_mem g (ht p))) using 1
      rw [he i, map_sub, map_sub]
      ring
  have both (p) (hp : p ∈ J * J) : g p ∈ K ∧ g (D p) ∈ K := by
    refine Submodule.mul_induction_on hp (fun x hx y hy => ?_) (fun _ _ h k => ?_)
    · have hx' := Ideal.mem_map_of_mem g hx
      have hy' := Ideal.mem_map_of_mem g hy
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul]
      exact ⟨Ideal.mul_mem_mul (hle hx') hy', add_mem
        (mul_comm (g (D y)) (g x) ▸ Ideal.mul_mem_mul (hz y) hx')
        (mul_comm (g (D x)) (g y) ▸ Ideal.mul_mem_mul (hz x) hy')⟩
    · rw [map_add, map_add, map_add]
      exact ⟨add_mem h.1 k.1, add_mem h.2 k.2⟩
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  obtain ⟨h1, h2⟩ := both _ (ht' p hp)
  have h := K.sub_mem h1 (K.add_mem (err p) h2)
  rwa [sub_add_cancel, sub_sub_cancel] at h

private theorem smooth_aux [HenselianRing A I] [Algebra A S] [Algebra.Smooth A S]
    (f : S →ₐ[A] A ⧸ I) :
    ∃ g : S →ₐ[A] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  obtain ⟨n, π, sur, fg⟩ := (Algebra.FinitePresentation.out (R:=A) (A:=S))
  let J := RingHom.ker π
  choose a ha using fun i => Ideal.Quotient.mk_surjective (f (π (X i)))
  have ea (p) : Ideal.Quotient.mk I (aeval a p) = f (π p) := by
    have : (Ideal.Quotient.mkₐ A I).comp (aeval a) = f.comp π := by
      ext i; rw [AlgHom.comp_apply, aeval_X]; exact ha i
    exact DFunLike.congr_fun this p
  obtain ⟨t, ht, ht'⟩ := infinitesimal π sur
  obtain ⟨D, hz, hd⟩ := euler a
  let H := fun i => t (X i) - D (t (X i))
  have hH (i) : a i - aeval a (H i) ∈ I := by
    rw [← Ideal.Quotient.eq, map_sub, hz, sub_zero, ha, ea, ht]
  obtain ⟨g, hg, hg'⟩ := fixed I H a hH (fun i j => by
    dsimp only [H]; rw [map_sub, map_sub, hd, sub_self])
  have hle : J.map g ≤ I := Ideal.map_le_iff_le_comap.mpr fun p hp =>
    show g p ∈ I from Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [hg', ea, show π p = 0 from hp, map_zero])
  have h := correct I J g hle t (fun p => show π _ = 0 from by rw [map_sub, ht, sub_self])
    ht' D (fun p => Ideal.Quotient.eq_zero_iff_mem.mp (by rw [hg', hz, map_zero])) hg
  have bot : J.map g = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I _
    (Ideal.FG.map fg g.toRingHom) h HenselianRing.jac
  have hk : J ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.mp bot.le
  refine ⟨π.liftOfSurjective sur g hk, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := sur y
  erw [AlgHom.liftOfSurjective_apply, hg', ea]

open scoped TensorProduct in
/-- A point of a smooth affine scheme over a quotient of a Henselian pair lifts. -/
public theorem smooth_lift [HenselianRing A I] [Algebra R A]
    [Algebra R S] [Algebra.Smooth R S] (f : S →ₐ[R] A ⧸ I) :
    ∃ g : S →ₐ[R] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  obtain ⟨g, h⟩ := smooth_aux I (Algebra.TensorProduct.lift
    (Algebra.ofId A (A ⧸ I)) f (fun _ _ => .all ..))
  refine ⟨(g.restrictScalars R).comp Algebra.TensorProduct.includeRight, fun y => ?_⟩
  simpa using h (1 ⊗ₜ[R] y)

end Smooth

open Polynomial

private theorem taylor2 (f : A[X]) (a : A) :
    ∃ q : A[X], ∀ x,
      f.eval (x+a) = f.eval a + x * (derivative f).eval a + x^2 * q.eval x := by
  refine ⟨(taylor a f).divX.divX, fun x => ?_⟩
  have h := X_mul_divX_add (taylor a f)
  nth_rw 1 [← X_mul_divX_add (taylor a f).divX] at h
  rw [coeff_divX, taylor_coeff_one, taylor_coeff_zero] at h
  rw [← taylor_eval]
  conv => lhs; rw [← h]
  simp only [eval_add, eval_mul, eval_X, eval_C]
  ring

/-- An ideal `I` contained in the Jacobson radical defines a Henselian pair if each
polynomial fixed-point equation `x = c + x^2 * q.eval x` with `c ∈ I` has a solution in `I`. -/
public lemma of_fixed (hj : I ≤ Ideal.jacobson ⊥)
    (solve : ∀ c ∈ I, ∀ q : A[X], ∃ x ∈ I, x = c + x^2 * q.eval x) :
    HenselianRing A I := by
  refine ⟨hj, fun f _ a ha hd => ?_⟩
  have := isLocalHom_of_le_jacobson_bot I hj
  obtain ⟨b, hb⟩ := (isUnit_of_map_unit _ _ hd).exists_right_inv
  obtain ⟨q, hq⟩ := taylor2 f a
  obtain ⟨x, hx, e⟩ := solve _ (I.mul_mem_left (-b) ha) (C (-b) * q)
  rw [eval_mul, eval_C] at e
  refine ⟨x+a, ?_, by rwa [add_sub_cancel_right]⟩
  rw [IsRoot.def, hq]
  linear_combination (derivative f).eval a * e - (f.eval a + x^2 * q.eval x) * hb

private lemma smaller [HenselianRing A I] (J : Ideal A) (hj : J ≤ I) : HenselianRing A J := by
  refine ⟨hj.trans HenselianRing.jac, fun f hm a ha hd => ?_⟩
  have := isLocalHom_of_le_jacobson_bot J (hj.trans HenselianRing.jac)
  have u := isUnit_of_map_unit _ _ hd
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian f hm a (hj ha) (u.map _)
  obtain ⟨q, hq⟩ := taylor2 f a
  have v : IsUnit ((derivative f).eval a + (b-a) * q.eval (b-a)) := by
    have := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hba, zero_mul, add_zero]
    exact u.map _
  refine ⟨b, hb, Ideal.Quotient.eq_zero_iff_mem.mp
    ((v.map (Ideal.Quotient.mk J)).mul_left_eq_zero.mp ?_)⟩
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_add, ← mul_assoc, ← pow_two]
  specialize hq (b-a)
  rw [sub_add_cancel, hb, add_assoc] at hq
  rw [← neg_eq_of_add_eq_zero_right hq.symm]
  exact neg_mem ha

section Integral

variable [Algebra A S]

/-- Fixed point over a finite extension: use coordinates for a finite spanning family
and apply the multivariate fixed point lemma over the base. -/
private lemma solve_finite [HenselianRing A I] [Module.Finite A S]
    (c : S) (hc : c ∈ I.map (algebraMap A S)) (q : S[X]) :
    ∃ x ∈ I.map (algebraMap A S), x = c + x^2 * q.eval x := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R:=A) (M:=S)
  let P := MvPolynomial (Fin n) A
  let X : Fin n → P := MvPolynomial.X
  let C : A →+* P := MvPolynomial.C
  let ev (g : P →ₐ[A] A) (y : Fin n → P) := ∑ i, g (y i) • s i
  have evC (g : P →ₐ[A] A) (v : Fin n → A) : ev g (C ∘ v) = ∑ i, v i • s i :=
    Finset.sum_congr rfl (fun i _ => by rw [show g ((C ∘ v) i) = v i from g.commutes _])
  choose r hr using fun b : S => (Submodule.mem_span_range_iff_exists_fun A).mp
    (show b ∈ Submodule.span A (Set.range s) from hs.symm ▸ trivial)
  let L (y : Fin n → P) (k : Fin n) :=
    ∑ i, ∑ j, X i * y j * C (r (s i * s j) k)
  have evL (g) (y) : ev g (L y) = ev g X * ev g y := by
    simp only [ev, L, map_sum, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have eq (a) : g (C a) = a := g.commutes a
    simp only [map_mul, eq, mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, hr, smul_mul_assoc, mul_smul_comm]
  have evadd (g y z) : ev g (y + z) = ev g y + ev g z := by
    simp only [ev, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  obtain ⟨y, hy⟩ : ∃ y, ∀ g, ev g y = q.eval (ev g X) := by
    induction q using Polynomial.induction_on' with
    | add _ _ i j =>
      obtain ⟨y, hy⟩ := i
      obtain ⟨z, hz⟩ := j
      exact ⟨y+z, fun g => by rw [evadd, hy, hz, eval_add]⟩
    | monomial n b =>
      simp only [eval_monomial]
      induction n with
      | zero => exact ⟨C ∘ r b, fun g => by rw [pow_zero, mul_one]; exact (evC g _).trans (hr b)⟩
      | succ n ih =>
        obtain ⟨z, hz⟩ := ih
        exact ⟨L z, fun g => by rw [evL, hz, pow_succ, mul_comm, mul_assoc]⟩
  obtain ⟨b, hb, hb'⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I s c).mp
    (by rwa [hs, Ideal.smul_top_eq_map])
  rw [Finsupp.sum_fintype b (fun i a => a • s i) (fun i => zero_smul A (s i))] at hb'
  let H := C ∘ ⇑b + L (L y)
  let o : P →ₐ[A] A := MvPolynomial.aeval 0
  have ox (i) : o (X i) = 0 := MvPolynomial.aeval_X _ _
  have oz (z k) : o (L z k) = 0 := by
    simp only [L, map_sum, map_mul, ox, zero_mul, Finset.sum_const_zero]
  have ha (i) : 0 - o (H i) ∈ I := by
    unfold H
    rw [Pi.add_apply, map_add, oz, add_zero, show o ((C ∘ b) i) = b i from o.commutes _, zero_sub]
    exact neg_mem (hb _)
  have hd (m k) : o (MvPolynomial.pderiv m (H k)) = 0 := by
    unfold H
    rw [Pi.add_apply, map_add, map_add]
    rw [Function.comp_apply, MvPolynomial.pderiv_C, map_zero, zero_add]
    generalize h : L y = z
    have ozz (j) : o (z j) = 0 := h ▸ oz y j
    unfold L
    simp only [map_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    simp only [map_mul, map_add, ox, ozz, zero_mul, mul_zero, add_zero]
  obtain ⟨g, hg, hg'⟩ := fixed I H 0 ha hd
  refine ⟨ev g X, ?_, ?_⟩
  · apply Submodule.sum_mem
    intro i _
    have hx : g (X i) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      ((hg' _).trans (congrArg _ (ox i) |>.trans (map_zero _)))
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx)
  · have e : ev g X = ev g H := Finset.sum_congr rfl fun i _ =>
      congrArg (· • s i) (hg i)
    rwa [evadd, evC, hb', evL, evL, hy, ← mul_assoc, ← pow_two] at e

private lemma desc (c : S) (hc : c ∈ I.map (algebraMap A S)) :
    ∃ s : Finset S, ∀ B : Subalgebra A S, (∀ x ∈ s, x ∈ B) →
      ∃ c' ∈ I.map (algebraMap A B), B.val c' = c := by
  classical
  have h : c ∈ I • (⊤ : Submodule A S) := by rwa [Ideal.smul_top_eq_map]
  refine Submodule.smul_induction_on h (fun a ha y _ => ?_) (fun _ _ i j => ?_)
  · refine ⟨{y}, fun B hB => ⟨algebraMap A B a * ⟨y, hB y (by simp)⟩,
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), ?_⟩⟩
    rw [map_mul, B.val.commutes, Algebra.smul_def]; rfl
  · obtain ⟨s, hs⟩ := i
    obtain ⟨t, ht⟩ := j
    refine ⟨s ∪ t, fun B hB => ?_⟩
    obtain ⟨x, hx, ex⟩ := hs B fun _ h => hB _ (Finset.mem_union_left _ h)
    obtain ⟨y, hy, ey⟩ := ht B fun _ h => hB _ (Finset.mem_union_right _ h)
    exact ⟨_, add_mem hx hy, by rw [map_add, ex, ey]⟩

private theorem integral_aux [HenselianRing A I] [Algebra.IsIntegral A S] :
    HenselianRing S (I.map (algebraMap A S)) := by
  classical
  apply of_fixed
  · apply le_sInf
    rintro m ⟨-, hm⟩
    exact Ideal.map_le_iff_le_comap.mpr (HenselianRing.jac.trans
      (sInf_le ⟨bot_le, Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
        Algebra.IsIntegral.isIntegral m⟩))
  intro c hc q
  obtain ⟨s, hs⟩ := desc I c hc
  let B := Algebra.adjoin A (↑(s ∪ q.coeffs : Finset S) : Set S)
  let v := B.val.toRingHom
  have : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Finset.finite_toSet _) (fun _ _ => Algebra.IsIntegral.isIntegral _)
  obtain ⟨c', hc', ec⟩ := hs B fun _ h => Algebra.subset_adjoin (Finset.mem_union_left _ h)
  have hq : q ∈ lifts v := (lifts_iff_coeffs_subset_range q).mpr (fun y h =>
    ⟨⟨y, Algebra.subset_adjoin (Finset.mem_union_right _ h)⟩, rfl⟩)
  obtain ⟨p, hp⟩ := (mem_lifts q).mp hq
  obtain ⟨x, hx, ex⟩ := solve_finite I c' hc' p
  refine ⟨v x, ?_, ?_⟩
  · have h := Ideal.mem_map_of_mem v hx
    rw [Ideal.map_map, show v.comp (algebraMap A B) = _ from
      RingHom.ext (B.val.commutes)] at h
    exact h
  · rw [← hp, eval_map_apply, ← map_pow, ← map_mul, ← (show v c' = c from ec), ← map_add, ← ex]

end Integral

/-- Integral extensions of a Henselian pair, with extended ideal,
are again Henselian. -/
public theorem integral [HenselianRing A I] (f : A →+* S) (h : f.IsIntegral) :
    HenselianRing S (I.map f) := by
  let := f.toAlgebra
  have : Algebra.IsIntegral A S := ⟨h⟩
  exact integral_aux I

end AbcDConjecture.RingTheory.HenselianPair
