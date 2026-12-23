/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.AlgHeight.Defs
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.NumberTheory.Height.NumberField
import AbcDConjecture.Transcendence.Arith.Adelic.Basic
import AbcDConjecture.Transcendence.Arith.Adelic.Defs
import AbcDConjecture.Transcendence.Arith.AlgHeight.Basic
import AbcDConjecture.Transcendence.Arith.AlgHeight.Scalar
import AbcDConjecture.Transcendence.Arith.AlgHeight.Logs
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.LocalSlopes
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.TropicalTransfer
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.IsBounded

/-!
# Comparisons for curve heights

Tropical expressions with equal slopes give heights equal up to a bounded error. This
compares divisor heights with arithmetic heights and gives boundedness for principal divisors
and compatibility with automorphisms.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Four.CurveHeight

open AbcDConjecture.Transcendence.Arith Filter

universe u v w

variable {k : Type u} {F : Type v} {ι : Type w} [Field k] [Field F] [Algebra k F]

private lemma logMax (a : Emb k) (x : k) :
    max (Real.log (a.abv x)) 0 = a.logsAff (fun _ : Unit ↦ x) := by
  have hn := a.logsAff_nonneg (x := fun _ : Unit ↦ x) (Set.finite_range _)
  refine le_antisymm (max_le ?_ hn) (a.logsAff_le (le_max_right _ _) (fun _ ↦
    (Real.le_exp_log _).trans (Real.exp_le_exp.mpr (le_max_left _ _))))
  by_cases hx : x = 0
  · simpa [hx] using hn
  exact (Real.log_le_iff_le_exp (a.abv.pos hx)).mpr
    (a.abv_le_exp_logsAff (Set.finite_range fun _ ↦ x) ())

private lemma logSup [Fintype ι] [Nonempty ι]
    (a : Emb k) (x : ι → k) (hx : ∀ i, x i ≠ 0) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ Real.log (a.abv (x i))) = a.logs x := by
  have h0 : x ≠ 0 := Function.ne_iff.mpr ⟨_, hx (Classical.ofNonempty)⟩
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (a.logs_le h0 fun i ↦ ?_)
  · exact (Real.log_le_iff_le_exp (a.abv.pos (hx i))).mpr (a.abv_le_exp_logs (Set.finite_range _) i)
  · exact (Real.le_exp_log _).trans (Real.exp_le_exp.mpr
      (Finset.le_sup' (fun j ↦ Real.log (a.abv (x j))) (Finset.mem_univ i)))

variable [IsCurve k F]

private lemma data_equiv [FinitenessOfSupport.{u, v} k]
    (σ : F ≃ₐ[k] F) (j : Place k F ≃ Place k F)
    (hord : ∀ P x, (j P).ord x = P.ord (σ x))
    (hres : ∀ P x, (j P).res x = P.res (σ x))
    {D : Divisor k F} {L} (h : Tropical D L) :
    ∃ D', Tropical D' (fun P ↦ L (j P)) ∧ ∀ P, D' P = D (j P) := by
  induction h with
  | zero => exact ⟨_, .zero, fun _ ↦ rfl⟩
  | @of_ne_zero x hx =>
    have e : (fun P ↦ ld x (j P)) = ld (σ x) := by
      funext P a
      rw [ld, ld, hres]
    rw [e]
    exact ⟨_, .of_ne_zero (by simpa using hx), fun _ ↦ by simp [hord]⟩
  | sub _ _ ih jh =>
    obtain ⟨_, h, eh⟩ := ih
    obtain ⟨_, g, eg⟩ := jh
    exact ⟨_, h.sub g, fun _ ↦ by simp [eh, eg]⟩
  | sup _ _ ih jh =>
    obtain ⟨_, h, eh⟩ := ih
    obtain ⟨_, g, eg⟩ := jh
    exact ⟨_, h.sup g, fun _ ↦ by simp [eh, eg]⟩

variable [RiemannRochBounds.{u, v} k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- The divisor height of an effective divisor is nonnegative. -/
public lemma divHt_nonneg (P : Place k F) {D : Divisor k F} (hD : 0 ≤ D) :
    0 ≤ divHt P D :=
  Emb.mean_nonneg ((loc_tropical D).light P) (loc_nonneg P hD)

private lemma compare {D : Divisor k F} {L} (h : Tropical D L) :
    ∃ C, ∀ P, |divHt P D - Emb.mean k (L P)| ≤ C :=
  (loc_tropical D).compare_abs h

/-- The height of a principal divisor is uniformly bounded in absolute value. -/
public lemma divHt_divs (x : F) : ∃ C, ∀ P : Place k F, |divHt P (divs x)| ≤ C := by
  obtain ⟨C, hC⟩ := compare (ld_tropical (k := k) x)
  refine ⟨C, fun P ↦ ?_⟩
  have e : Emb.mean k (ld x P) = 0 := Emb.product_formula (P.res x)
  simpa [e] using hC P

/-- The height of the pole divisor agrees, up to bounded error, with the height of the residue. -/
public lemma divHt_poles (x : F) :
    ∃ C, ∀ P : Place k F, |divHt P (poles x) - NumberField.absLogHeight₁ (P.res x)| ≤ C := by
  obtain ⟨C, hC⟩ := compare ((ld_tropical (k := k) x).sup .zero)
  refine ⟨C, fun P ↦ ?_⟩
  have e : (ld x ⊔ 0) P = fun a ↦ a.logsAff (fun _ : Unit ↦ P.res x) :=
    funext fun a ↦ logMax a (P.res x)
  rw [absLogHeight₁_eq_affineHeight, ← Emb.mean_logsAff (Set.finite_range _), ← e]
  exact hC P

/-- The line divisor height agrees, up to bounded error, with the projective height of the
residue tuple. -/
public lemma divHt_lineDiv [Finite ι] [Nonempty ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ C, ∀ P : Place k F, |divHt P (lineDiv k x) - projectiveHeight (fun i ↦ P.res (x i))| ≤ C := by
  let := Fintype.ofFinite ι
  let L := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ld (k := k) (x i)
  have ht : Tropical (lineDiv k x) L :=
    Tropical.sup' _ _ (fun i ↦ ld_tropical (x i))
  obtain ⟨C, hC⟩ := compare ht
  have hev : ∀ᶠ P : Place k F in cofinite, ∀ i, P.res (x i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (hx i)
  let err (P : Place k F) := |divHt P (lineDiv k x) - projectiveHeight (fun i ↦ P.res (x i))|
  suffices h : ∀ᶠ P in cofinite, err P ≤ C from
    (IsBoundedUnder.bddAbove_range_of_cofinite (f := err) ⟨C, h⟩).imp fun _ hc P ↦
      hc (Set.mem_range_self P)
  filter_upwards [hev] with P hP
  have e : L P = fun a ↦ a.logs (fun i ↦ P.res (x i)) := by
    funext a
    unfold L
    rw [Finset.sup'_apply, Finset.sup'_apply]
    exact logSup a _ hP
  dsimp only [err]
  rw [← Emb.mean_logs (Set.finite_range _), ← e]
  exact hC P

/-- Transporting a divisor and its evaluation place by an automorphism preserves the height
up to a uniform bounded error. -/
public lemma divHt_equiv (σ : F ≃ₐ[k] F) (j : Place k F ≃ Place k F)
    (hord : ∀ P x, (j P).ord x = P.ord (σ x))
    (hres : ∀ P x, (j P).res x = P.res (σ x))
    (D D' : Divisor k F) (hD : ∀ P, D' P = D (j P)) :
    ∃ C, ∀ P : Place k F, |divHt (j P) D - divHt P D'| ≤ C := by
  obtain ⟨d, hd, ed⟩ := data_equiv σ j hord hres (loc_tropical D)
  have : d = D' := Finsupp.ext fun P ↦ (ed P).trans (hD P).symm
  subst d
  exact hd.compare_abs (loc_tropical D')

end AbcDConjecture.Vojta.Unbounded.Four.CurveHeight
