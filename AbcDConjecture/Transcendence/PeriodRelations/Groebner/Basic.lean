/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.PWO
import Mathlib.Order.WellQuasiOrder

/-!
# Gröbner bases, basic notions

Gröbner bases and division with respect to a monomial order on exponent vectors.
-/

@[expose] public section
noncomputable section
namespace AbcDConjecture.Transcendence.PeriodRelations.Groebner

open MvPolynomial
open scoped MonomialOrder

universe u

/-- Universe-specialized monomial orders, still covering all possible orders. -/
abbrev MonOrd (σ : Type u) := MonomialOrder.{u, u} σ

variable {σ : Type*} {K : Type*} [Field K]

variable (m : MonOrd σ) (I : Ideal (MvPolynomial σ K))

/-- Exponent vectors of leading terms. -/
def initial : Set (σ →₀ ℕ) := {d | ∃ p ∈ I, p ≠ 0 ∧ m.degree p = d}

def standard : Set (σ →₀ ℕ) := (initial m I)ᶜ

/-- Minimal missing exponent vectors for the standard lower set. -/
def corners : Set (σ →₀ ℕ) := {d | Minimal (· ∈ initial m I) d}

/-- A finite Gröbner basis. We take the convention of excluding zero
(polynomial 0 may always be removed). -/
structure IsGB (G : Finset (MvPolynomial σ K)) : Prop where
  mem : ∀ ⦃p⦄, p ∈ G → p ∈ I
  ne : ∀ ⦃p⦄, p ∈ G → p ≠ 0
  dvd : ∀ ⦃d⦄, d ∈ initial m I → ∃ p ∈ G, m.degree p ≤ d

/-- Reduced Gröbner basis. Degree minimality, monicity and
standard tails; these imply no two elements have the same leading monomial. -/
structure IsRGB (G : Finset (MvPolynomial σ K)) : Prop extends IsGB m I G where
  corner : ∀ ⦃p⦄, p ∈ G → m.degree p ∈ corners m I
  monic : ∀ ⦃p⦄, p ∈ G → m.Monic p
  tail : ∀ ⦃p⦄, p ∈ G → ∀ ⦃d⦄, d ∈ p.support → d ≠ m.degree p → d ∈ standard m I

/-- Relation ideal. -/
def rel (k : Type*) [CommSemiring k] {A : Type*} [CommSemiring A] [Algebra k A]
    (x : σ → A) : Ideal (MvPolynomial σ k) := RingHom.ker (aeval x)

variable {m I} {d e : σ →₀ ℕ} {p q : MvPolynomial σ K} {G : Finset (MvPolynomial σ K)}

theorem degree_mem_initial (hp : p ∈ I) (hne : p ≠ 0) :
    m.degree p ∈ initial m I := ⟨_, hp, hne, rfl⟩

theorem degree_monomial_eq {c : K} (hc : c ≠ 0) :
    m.degree (monomial d c) = d := by
  classical
  rw [MonomialOrder.degree_monomial, ite_eq_right hc]

theorem initial_upper (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) :
    IsUpperSet (initial m I) := by
  rintro d e hle ⟨p, hp, hp0, rfl⟩
  have h : monomial (e - m.degree p) (1 : K) ≠ 0 := by simp
  refine ⟨_, I.mul_mem_left _ hp, mul_ne_zero h hp0, ?_⟩
  rw [MonomialOrder.degree_mul h hp0, degree_monomial_eq one_ne_zero, tsub_add_cancel_of_le hle]

theorem finite_corners (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) [Finite σ] :
    (corners m I).Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain
    (fun _ ha _ hb hne hab ↦ hne (Minimal.eq_of_ge hb ha.1 hab).symm)

theorem lcomb_mem {ι : Type*} {p : ι → MvPolynomial σ K} (h : ∀ i, p i ∈ I)
    (g : ι →₀ MvPolynomial σ K) :
    Finsupp.linearCombination _ p g ∈ I := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact I.sum_mem fun i _ ↦ I.smul_mem _ (h i)

variable (m I)

theorem standard_isCompl :
    IsCompl (restrictSupport K (standard m I)) (I.restrictScalars K) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun p hp hp' ↦ ?_
    by_contra h
    exact (mem_restrictSupport_iff _).mp hp (m.degree_mem_support h)
      (degree_mem_initial hp' h)
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    obtain ⟨g, r, eq, _, hr⟩ :=
      m.div_set (B := {q | q ∈ I ∧ q ≠ 0}) (fun q hq ↦
        isUnit_iff_ne_zero.mpr (mt MonomialOrder.leadingCoeff_eq_zero_iff.mp hq.2)) p
    refine Submodule.mem_sup.mpr ⟨r, (mem_restrictSupport_iff _).mpr ?_, _,
      lcomb_mem (fun q ↦ q.2.1) g, (add_comm ..).trans eq.symm⟩
    rintro c hc ⟨q, hq, hq0, rfl⟩
    exact hr _ hc q ⟨hq, hq0⟩ le_rfl

/-- Normal form: remainder reduced modulo the ideal. -/
def nf : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  Submodule.projection _ _ (standard_isCompl m I)

theorem sub_nf_mem (p) : p - nf m I p ∈ I :=
  Submodule.sub_projection_mem (standard_isCompl m I) p

theorem support_nf (p) : ↑(nf m I p).support ⊆ standard m I :=
  (mem_restrictSupport_iff _).mp (Submodule.projection_apply_mem ..)

variable {m I}

theorem nf_eq_zero : nf m I p = 0 ↔ p ∈ I := by
  rw [← LinearMap.mem_ker, nf, Submodule.ker_projection]
  rfl

theorem nf_eq_self : nf m I p = p ↔ ↑p.support ⊆ standard m I := by
  rw [nf, Submodule.projection_eq_self_iff, mem_restrictSupport_iff]

theorem nf_eq_nf : nf m I p = nf m I q ↔ p - q ∈ I := by
  rw [← sub_eq_zero, ← map_sub, nf_eq_zero]

theorem nf_eq : nf m I p = q ↔ p - q ∈ I ∧ ↑q.support ⊆ standard m I :=
  ⟨by rintro rfl; exact ⟨sub_nf_mem .., support_nf ..⟩,
    fun h ↦ (nf_eq_nf.mpr h.1).trans (nf_eq_self.mpr h.2)⟩

/-- Canonical relation row for a monomial, zero if standard. -/
def row (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) (d : σ →₀ ℕ) :
    MvPolynomial σ K := monomial d 1 - nf m I (monomial d 1)

theorem row_eq
    (hp : p ∈ I) (hc : AddMonoidAlgebra.coeff p d = 1)
    (ht : ∀ e ∈ p.support, e ≠ d → e ∈ standard m I) :
    row m I d = p := by
  classical
  rw [row, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add']
  symm
  rw [nf_eq, sub_sub_cancel]
  refine ⟨hp, fun e he ↦ ?_⟩
  replace he := mem_support_iff.mp he
  rw [coeff_sub, coeff_monomial] at he
  by_cases hd : e = d
  · rw [hd, ite_eq_left rfl, hc, sub_self] at he
    exact (he rfl).elim
  rw [ite_eq_right (Ne.symm hd), zero_sub, neg_ne_zero] at he
  exact ht e (mem_support_iff.mpr he) hd

theorem IsGB.degree_initial (h : IsGB m I G) (hp : p ∈ G) :
    m.degree p ∈ initial m I :=
  degree_mem_initial (h.mem hp) (h.ne hp)

theorem IsGB.initial_iff (h : IsGB m I G) :
    d ∈ initial m I ↔ ∃ p ∈ G, m.degree p ≤ d :=
  ⟨fun hd => h.dvd hd, by
    rintro ⟨p, hp, hpd⟩
    exact initial_upper m I hpd (h.degree_initial hp)⟩

theorem IsGB.standard_iff (h : IsGB m I G) :
    d ∈ standard m I ↔ ∀ p ∈ G, ¬ m.degree p ≤ d := by
  simp [standard, h.initial_iff]

theorem IsGB.has_corner (h : IsGB m I G) (hd : d ∈ corners m I) :
    ∃ p ∈ G, m.degree p = d := by
  obtain ⟨p, hp, hpd⟩ := h.dvd hd.1
  exact ⟨p, hp, (Minimal.eq_of_ge hd (h.degree_initial hp) hpd).symm⟩

theorem IsRGB.row_degree (h : IsRGB m I G) (hp : p ∈ G) :
    row m I (m.degree p) = p :=
  row_eq (h.mem hp) (h.monic hp) (fun _ he => h.tail hp he)

theorem IsRGB.mem_iff (h : IsRGB m I G) :
    p ∈ G ↔ ∃ d ∈ corners m I, row m I d = p := by
  refine ⟨fun hp ↦ ⟨_, h.corner hp, h.row_degree hp⟩, ?_⟩
  rintro ⟨d, hd, rfl⟩
  obtain ⟨q, hq, rfl⟩ := h.has_corner hd
  rwa [h.row_degree hq]

theorem IsRGB.unique (h : IsRGB m I G) {H} (h' : IsRGB m I H) : G = H := by
  ext p
  rw [h.mem_iff, h'.mem_iff]

section
variable [Finite σ]

/-- Reduced Gröbner basis. -/
def rgb (m : MonOrd σ) (I : Ideal (MvPolynomial σ K)) : Finset (MvPolynomial σ K) :=
  ((finite_corners m I).image (row m I)).toFinset

end

theorem IsGB.span (h : IsGB m I G) : Ideal.span (G : Set _) = I := by
  refine le_antisymm (Ideal.span_le.mpr fun _ hp ↦ h.mem hp) ?_
  intro p hp
  obtain ⟨g, r, eq, _, hr⟩ :=
    m.div_set (B := (G : Set _)) (fun q hq ↦
      isUnit_iff_ne_zero.mpr (mt MonomialOrder.leadingCoeff_eq_zero_iff.mp (h.ne hq))) p
  have he : nf m I p = r := by
    rw [nf_eq]
    refine ⟨?_, fun d hd ↦ h.standard_iff.mpr (hr d hd)⟩
    rw [eq, add_sub_cancel_right]
    exact lcomb_mem (fun q ↦ h.mem q.2) g
  rw [nf_eq_zero.mpr hp] at he
  rw [eq, ← he, add_zero]
  exact lcomb_mem (fun q ↦ Ideal.subset_span q.2) g

theorem IsGB.zero (h : IsGB m I G) (p) (hp : p ∈ I)
    (hsupp : ∀ d ∈ p.support, ∀ q ∈ G, ¬ m.degree q ≤ d) : p = 0 := by
  by_contra hn
  obtain ⟨q, hq, le⟩ := h.dvd (degree_mem_initial hp hn)
  exact hsupp _ (m.degree_mem_support hn) q hq le

/-- Monomials in elements of a commutative monoid. -/
def mpow {A : Type*} [CommMonoid A] (x : σ → A) (d : σ →₀ ℕ) : A :=
  d.prod fun i n => x i ^ n

section
variable {A : Type*} [CommMonoid A] (x : σ → A)

@[simp] theorem mpow_zero : mpow x 0 = 1 := by simp [mpow]

@[simp] theorem mpow_single (i : σ) (n : ℕ) : mpow x (.single i n) = x i ^ n := by
  simp [mpow]

theorem mpow_add (d e : σ →₀ ℕ) : mpow x (d + e) = mpow x d * mpow x e := by
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])
end

section
variable {A : Type*} [CommRing A] [Algebra K A] (x : σ → A)

theorem aeval_mon (c : K) : aeval x (monomial d c) = c • mpow x d := by
  rw [aeval_monomial, Algebra.smul_def, mpow]

theorem aeval_sum_support (p : MvPolynomial σ K) :
    aeval x p = ∑ d ∈ p.support, p.coeff d • mpow x d := by
  conv_lhs => rhs; rw [p.as_sum]
  simp_rw [map_sum, aeval_mon]

theorem span_mpow_eq (S : Set (σ →₀ ℕ)) :
    Submodule.span K (mpow x '' S) =
      (restrictSupport K S).map (aeval x).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨d, hd, rfl⟩
    refine ⟨monomial d 1, ?_, (aeval_mon ..).trans (one_smul ..)⟩
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro e he
    rwa [Finset.mem_singleton.mp (support_monomial_subset he)]
  · rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_restrictSupport_iff] at hp
    rw [AlgHom.toLinearMap_apply, aeval_sum_support]
    exact Submodule.sum_mem _ fun d hd =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hp hd, rfl⟩)

end

end AbcDConjecture.Transcendence.PeriodRelations.Groebner
