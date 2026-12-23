/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Arithmetic.Relation
public import AbcDConjecture.Geometry.Coordinate
public import AbcDConjecture.Identities.RootCount
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Radical.NatInt
import AbcDConjecture.ABC.Curve.HomogeneousEvaluation
import AbcDConjecture.Arithmetic.SubsumDensity
import AbcDConjecture.Arithmetic.SubsumDilation
import AbcDConjecture.Arithmetic.ThinSpecializations
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card

/-! # Components forced by an exceptional height bound -/

public section

open scoped BigOperators
open UniqueFactorizationMonoid

namespace AbcDConjecture

/-- An exceptional equation for the exponent `1 + ε` contains the subsum hyperplanes and
vanishes identically on every integer polynomial identity above that slope (Proposition 4.1). -/
theorem subsum_dvd_and_aeval_eq_zero_of_radical_bound
    (n : ℕ) (hn : 2 ≤ n) (ε : ℝ)
    (hε : ε ∈ Set.Ioo 0 1) (P : MvPolynomial (Fin n) ℚ) (_hP : P ≠ 0)
    (hhom : P.IsHomogeneous P.totalDegree)
    (hbound : ∃ C : ℝ, ∀ x : Fin (n + 1) → ℤ, IsPrimitiveRelation Finset.univ x →
      MvPolynomial.eval (fun i ↦ (x i.succ : ℚ)) P ≠ 0 →
      (Finset.univ.sup fun i ↦ (x i).natAbs : ℕ) ≤
        C * ((radical (∏ i, (x i).natAbs) : ℕ) : ℝ) ^ (1 + ε)) :
    (∀ I : Finset (Fin (n + 1)), 2 ≤ I.card → I.card ≤ n - 1 →
      (∑ i ∈ I, zeroSumCoord ℚ n i) ∣ P) ∧
    (∀ x : Fin (n + 1) → Polynomial ℤ,
      let xbar := fun i ↦ (x i).map (Int.castRingHom (AlgebraicClosure ℚ))
      IsNonconstantPolynomialRelation xbar →
      (1 + ε) * ((geometricRootCount xbar : ℝ) - 2) < (maxCoordinateDegree x : ℝ) →
      MvPolynomial.aeval (fun i ↦ (x i.succ).map (Int.castRingHom ℚ)) P = 0) := by
  classical
  obtain ⟨C, hC⟩ := hbound
  have ha : 0 ≤ 1 + ε := add_nonneg zero_le_one hε.1.le
  constructor
  · intro I hI hI'
    have hJ : 2 ≤ Iᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    apply Arithmetic.subsum_dvd_of_vanishing I hI hJ P
    exact Arithmetic.eval_eq_zero_of_two_blocks ha P hhom hC I
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  · intro x
    dsimp only
    intro hrel hslope
    let f (i : Fin n) := (x i.succ).map (Int.castRingHom ℚ)
    change MvPolynomial.aeval f P = 0
    by_contra hne
    obtain ⟨r, u, z, hr, _, hprim, hval, hlarge⟩ := Arithmetic.exists_thin_specialization
      x hrel ha hslope _ hne C
    apply (not_le_of_gt hlarge) (hC z hprim ?_)
    intro hz
    apply hr
    have hv : (fun i ↦ (f i).eval r) = u • (fun i : Fin n ↦ (z i.succ : ℚ)) :=
      funext fun i ↦ hval i.succ
    have hcomp := DFunLike.congr_fun
      (MvPolynomial.comp_aeval (f := f) (Polynomial.aeval r)) P
    change (MvPolynomial.aeval f P).eval r = 0
    calc
      _ = MvPolynomial.eval (fun i ↦ (f i).eval r) P := by
        simpa only [AlgHom.comp_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
          Polynomial.eval₂_id, MvPolynomial.aeval_eq_eval] using hcomp
      _ = 0 := by rw [hv, ABC.Curve.eval_smul hhom, hz, mul_zero]

end AbcDConjecture
