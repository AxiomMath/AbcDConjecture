/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Basic facts about plane curves and their coordinate rings

An irreducible equation meeting the chart complement has a unique normalization. The two
coordinate functions generate the function field, and the four homogeneous coordinates are
nonzero in it.
-/

public section

namespace AbcDConjecture.Vojta.Unbounded.Four

open AbcDConjecture.Transcendence (qbar)
open MvPolynomial

/-- Divisibility of equations gives inclusion of their loci. -/
lemma locus_subset_of_dvd {p q : Poly} (h : p ∣ q) : locus p ⊆ locus q := by
  rintro x ⟨hx, hp⟩
  exact ⟨hx, zero_dvd_iff.mp (hp ▸ map_dvd (eval x) h)⟩

/-- Normalize an irreducible equation by dividing by its leading coefficient. -/
lemma exists_curve {p : Poly} (hp : Irreducible p) (h : (locus p).Nonempty) :
    ∃ s : Curve, Associated p s.poly := by
  let c := MonomialOrder.lex.leadingCoeff p
  have hc : c ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hp.ne_zero
  have hu : IsUnit c⁻¹ := isUnit_iff_ne_zero.mpr <| inv_ne_zero hc
  have ha := associated_mul_unit_right p _ (hu.map C)
  refine ⟨⟨_, ha.irreducible hp, ?_, h.mono (locus_subset_of_dvd ha.dvd)⟩, ha⟩
  rw [MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C]
  exact mul_inv_cancel₀ hc

namespace Curve

/-- Two normalized plane equations that differ by a unit define the same curve. -/
lemma eq_of_associated {s t : Curve} (h : Associated s.poly t.poly) : s = t := by
  obtain ⟨u, hu⟩ := h
  rw [totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2] at hu
  have hc := congrArg MonomialOrder.lex.leadingCoeff hu
  rw [MonomialOrder.leadingCoeff_mul, s.valid.monic, t.valid.monic,
    MonomialOrder.leadingCoeff_C, one_mul] at hc
  rw [hc, map_one, mul_one] at hu
  exact Curve.ext hu

variable (s : Curve)

/-- The defining polynomial has positive total degree. -/
lemma m_pos : 0 < s.m := by
  apply Nat.pos_of_ne_zero
  intro he
  obtain ⟨x, -, hp⟩ := s.valid.meets
  have hc := totalDegree_eq_zero_iff_eq_C.mp he
  rw [hc, eval_C] at hp
  exact s.valid.irr.ne_zero (by rw [hc, hp, map_zero])

/-- Substitution of the coordinate functions is the quotient map followed by localization. -/
lemma aeval_apply (p : Poly) :
    aeval (R := qbar) s.χ p =
      (@algebraMap s.CoordRing s.Fn _ _ (instCoordRingAlgebraFn s))
        (Ideal.Quotient.mk s.ideal p) := by
  have he : aeval (R := qbar) s.χ =
      (IsScalarTower.toAlgHom qbar s.CoordRing s.Fn).comp
        (Ideal.Quotient.mkₐ qbar s.ideal) := by
    ext i
    rw [aeval_X]
    rfl
  rw [he]
  rfl

/-- A polynomial vanishes on the coordinate functions exactly when the equation divides it. -/
lemma aeval_ker (p : Poly) : aeval s.χ p = 0 ↔ s.poly ∣ p := by
  rw [s.aeval_apply]
  exact (IsFractionRing.to_map_eq_zero_iff (R := s.CoordRing) (K := s.Fn)).trans
    (Ideal.Quotient.eq_zero_iff_dvd s.poly p)

/-- The coordinate functions satisfy the defining equation. -/
lemma aeval_poly : aeval s.χ s.poly = 0 := (s.aeval_ker _).mpr dvd_rfl

/-- An intermediate field containing both coordinate functions is the entire function field. -/
lemma eq_top (A : IntermediateField qbar s.Fn) (h : ∀ i, s.χ i ∈ A) : A = ⊤ := by
  have mem (x : s.CoordRing) :
      (@algebraMap s.CoordRing s.Fn _ _ (instCoordRingAlgebraFn s)) x ∈ A := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    let lift (i) : A := ⟨_, h i⟩
    have he : A.val (aeval lift p) = aeval s.χ p := comp_aeval_apply lift A.val p
    rw [← s.aeval_apply, ← he]
    exact Subtype.property _
  refine top_unique fun x _ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective s.CoordRing x
  exact A.div_mem (mem a) (mem b)

/-- The four homogeneous coordinates generate the function field over the ground field. -/
lemma f_generate : IntermediateField.adjoin qbar (Set.range s.f) = ⊤ := by
  apply s.eq_top
  intro i
  apply IntermediateField.subset_adjoin
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

end Curve

/-- Homogeneous coordinates in the affine chart commute with a ring homomorphism. -/
lemma map_coords {R S : Type} [CommRing R] [CommRing S]
    {F : Type} [FunLike F R S] [RingHomClass F R S]
    (φ : F) (x : Fin 2 → R) (i : Fin 4) :
    φ (coords x i) = coords (φ ∘ x) i := by
  fin_cases i <;> simp [coords]

/-- Since the curve meets the boundary complement, no homogeneous coordinate is zero
in the function field. -/
lemma Curve.f_ne_zero (s : Curve) (i : Fin 4) : s.f i ≠ 0 := by
  obtain ⟨x, hx, hp⟩ := s.valid.meets
  intro h
  have hdiv : s.poly ∣ coords X i := by
    rw [← s.aeval_ker, map_coords, show aeval s.χ ∘ X = s.χ from funext (aeval_X _)]
    exact h
  have hz := (locus_subset_of_dvd hdiv ⟨hx, hp⟩).2
  rw [map_coords, show eval x ∘ X = x from funext fun _ ↦ eval_X ..] at hz
  exact hx i hz

end AbcDConjecture.Vojta.Unbounded.Four
