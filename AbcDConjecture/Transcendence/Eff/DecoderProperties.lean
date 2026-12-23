/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Eff.ExternalDefs
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Basic

/-! # Coverage of the rational, algebraic and polynomial decoders

Every real algebraic number admits a code isolating its root in a rational interval.
This also gives surjective complex and polynomial decoders without assuming an algorithm
for selecting isolating intervals.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Effective

open Function

def encodeRat (q : ℚ) : RatCode := (q.num, q.den)

@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := Rat.num_div_den q

section
open Polynomial

theorem surjective_decodeCoeff : Surjective decodeCoeff := by
  intro p
  induction p using (InvImage.wf degree wellFounded_lt).induction with
  | h p ih =>
    by_cases h : p = 0
    · exact ⟨[], h.symm⟩
    obtain ⟨l, hl⟩ := ih p.divX (degree_divX_lt h)
    refine ⟨encodeRat (p.coeff 0) :: l, ?_⟩
    change C (decodeRat _) + X * decodeCoeff l = p
    rw [decodeRat_encodeRat, hl, add_comm, X_mul_divX_add]

/-- Isolation and description of an algebraic number. -/
theorem exists_describes (x : algebraicClosure ℚ ℝ) :
    ∃ z : AlgCode, ∀ y : ℝ, z.describes y ↔ y = x := by
  obtain ⟨p, hp, hx⟩ := mem_algebraicClosure_iff.mp x.property
  let bad := p.rootSet ℝ \ {(x : ℝ)}
  have hf : bad.Finite := (rootSet_finite p ℝ).sdiff
  have hg : (x : ℝ) ∈ badᶜ := by simp [bad]
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hf.isClosed.isOpen_compl.mem_nhds hg)
  obtain ⟨s, has, hs⟩ := exists_rat_btwn ha
  obtain ⟨t, ht, htb⟩ := exists_rat_btwn hb
  obtain ⟨l, hl⟩ := surjective_decodeCoeff p
  refine ⟨(l, encodeRat s, encodeRat t), fun y => ?_⟩
  simp only [AlgCode.describes, decodeRat_encodeRat, hl]
  refine ⟨?_, by rintro rfl; exact ⟨hs, ht, hx⟩⟩
  rintro ⟨h₁,h₂,hy⟩
  by_contra hn
  exact hab ⟨has.trans h₁, h₂.trans htb⟩ ⟨mem_rootSet.mpr ⟨hp,hy⟩, hn⟩

theorem surjective_decodeAlg : Surjective decodeAlg := by
  intro x
  obtain ⟨z,h⟩ := exists_describes x
  refine ⟨z, ?_⟩
  have hu : ∃! y : algebraicClosure ℚ ℝ, z.describes y :=
    ⟨x, (h _).mpr rfl, fun y hy => Subtype.ext ((h y).mp hy)⟩
  rw [decodeAlg, dite_eq_left hu]
  exact Subtype.ext ((h _).mp hu.exists.choose_spec)

/-- Characterization of the real decoder including invalid codes. -/
theorem decodeAlg_graph (z : AlgCode) (x : ℝ) :
    x = (decodeAlg z : ℝ) ↔
      ((∃! y, z.describes y) → z.describes x) ∧
      (¬(∃! y, z.describes y) → x = 0) := by
  by_cases hp : decodeCoeff z.1 = 0
  · have lesser (y : ℝ) (hy : z.describes y) :
        ∃ r : algebraicClosure ℚ ℝ, (r : ℝ) ≠ y ∧ z.describes r := by
      obtain ⟨r,hr,hry⟩ := exists_rat_btwn hy.1
      exact ⟨⟨r, (algebraicClosure ℚ ℝ).algebraMap_mem r⟩, hry.ne, hr, hry.trans hy.2.1,
        by rw [hp, map_zero]⟩
    have hu : ¬(∃! y, z.describes y) := by
      rintro ⟨y,hy,h⟩
      obtain ⟨r,hr,hd⟩ := lesser _ hy
      exact hr (h _ hd)
    have hu' : ¬(∃! y : algebraicClosure ℚ ℝ, z.describes y) := by
      rintro ⟨y,hy,h⟩
      obtain ⟨r,hr,hd⟩ := lesser _ hy
      exact hr (congrArg _ (h r hd))
    rw [decodeAlg, dite_eq_right hu']
    simp only [hu, IsEmpty.forall_iff, true_and, not_false_eq_true, forall_const]
    rfl
  have alg (y : ℝ) (hy : z.describes y) : y ∈ algebraicClosure ℚ ℝ :=
    mem_algebraicClosure_iff.mpr ⟨_, hp, hy.2.2⟩
  have e : (∃! y, z.describes y) ↔ (∃! y : algebraicClosure ℚ ℝ, z.describes y) := by
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y, alg y hy⟩,hy,fun _ hz => Subtype.ext (h _ hz)⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨y,hy,fun w hw => congrArg Subtype.val (h ⟨w, alg w hw⟩ hw)⟩
  by_cases hu : ∃! y, z.describes y
  · rw [decodeAlg, dite_eq_left (e.mp hu)]
    have h := (e.mp hu).exists.choose_spec
    exact ⟨by rintro rfl; exact ⟨fun _ => h, fun hn => (hn hu).elim⟩,
      fun a => hu.unique (a.1 hu) h⟩
  · rw [decodeAlg, dite_eq_right (hu ∘ e.mpr)]
    simp [hu]

end

theorem ofReal_qbar (x : ℝ) :
    (x : ℂ) ∈ qbar ↔ x ∈ algebraicClosure ℚ ℝ := by
  rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]
  let φ := Complex.ofRealAm.restrictScalars ℚ
  exact isAlgebraic_algHom_iff φ φ.injective

theorem star_qbar {z : ℂ} (h : z ∈ qbar) : starRingEnd ℂ z ∈ qbar :=
  let φ := Complex.conjAe.toAlgHom.restrictScalars ℚ
  mem_algebraicClosure_iff.mpr ((isAlgebraic_algHom_iff φ φ.injective).mpr
    (mem_algebraicClosure_iff.mp h))

theorem re_mem_alg {z : ℂ} (h : z ∈ qbar) : z.re ∈ algebraicClosure ℚ ℝ := by
  rw [← ofReal_qbar, Complex.re_eq_add_conj]
  exact qbar.div_mem (qbar.add_mem h (star_qbar h)) (ofNat_mem _ _)

theorem im_mem_alg {z : ℂ} (h : z ∈ qbar) : z.im ∈ algebraicClosure ℚ ℝ := by
  rw [← ofReal_qbar, Complex.im_eq_sub_conj]
  exact qbar.div_mem (qbar.sub_mem h (star_qbar h)) (qbar.mul_mem (ofNat_mem _ _)
    (mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic))

theorem surjective_decodeComplex : Surjective decodeComplex := by
  rintro ⟨z,h⟩
  obtain ⟨x,hx⟩ := surjective_decodeAlg ⟨_,re_mem_alg h⟩
  obtain ⟨y,hy⟩ := surjective_decodeAlg ⟨_,im_mem_alg h⟩
  refine ⟨(x,y), ?_⟩
  simp only [decodeComplex, hx, hy]
  rfl

open MvPolynomial

section
variable {α : Type} {R : Type*} [CommSemiring R]
variable (dec : α → R) (n : ℕ)

@[simp] theorem decodePoly_nil : decodePoly dec n [] = 0 := by simp [decodePoly]

@[simp] theorem decodePoly_const (z : α) :
    decodePoly dec n [([], z)] = C (dec z) := by
  simp [decodePoly]

@[simp] theorem decodePoly_append (l r : PolyCode α) :
    decodePoly dec n (l ++ r) = decodePoly dec n l + decodePoly dec n r := by
  simp [decodePoly]

theorem decodePoly_mul_X (l : PolyCode α) (i : Fin n) :
    decodePoly dec n (l.map fun t => (i.val :: t.1, t.2)) = decodePoly dec n l * X i := by
  unfold decodePoly
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, dite_eq_left i.isLt, Fin.eta]
    rw [ih, add_mul, mul_assoc, mul_comm (X i)]

end

end AbcDConjecture.Transcendence.Effective
