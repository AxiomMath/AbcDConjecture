/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Fields.Kaehler
public import AbcDConjecture.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Derivation.Basic

/-!
# Pivoting vertically

A pivot polynomial with maximal vertical logarithmic derivative lets us clear the vertical
parts of a finite family of monic tests by subtracting integral multiples of the pivot dlog.
The remaining forms are integral and horizontal.
-/

noncomputable section
namespace AbcDConjecture.Vojta.Unbounded.Switch.ValuativeDomination

open AbcDConjecture.Vojta.Geometry AbcDConjecture.Transcendence.Fields
open Polynomial KaehlerDifferential

variable {K : Type} [Field K] [CharZero K]

/-- Ordinary polynomial differentiation modulo horizontal forms. -/
public lemma D_eval_sub (s : Set K) (p : K[X])
    (hp : ∀ n, p.coeff n ∈ Algebra.adjoin ℚ s) (t : K) :
    D ℚ K (p.eval t) - (derivative p).eval t • D ℚ K t ∈ dSpan ℚ s := by
  rw [← dSpan_adjoin, ← ker_dProj, LinearMap.mem_ker, map_sub, map_smul, dProj_D, dProj_D]
  let E := IntermediateField.adjoin ℚ s
  obtain ⟨q, rfl⟩ : ∃ q : E[X], q.map (algebraMap E K) = p :=
    (mem_map_range _).mpr fun n =>
      ⟨⟨_, IntermediateField.algebra_adjoin_le_adjoin ℚ s (hp n)⟩, rfl⟩
  rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, Derivation.map_aeval, sub_self]

private def vert (t : K) (p : K[X]) : K :=
  (p.eval t)⁻¹ * (derivative p).eval t

private lemma vert_spec (s : Set K) (p : K[X])
    (hp : ∀ n, p.coeff n ∈ Algebra.adjoin ℚ s) (t : K) :
    dlog ℚ (p.eval t) - vert t p • D ℚ K t ∈ dSpan ℚ s := by
  rw [dlog, vert, mul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (D_eval_sub s p hp t)

/-- Replace finitely many monic tests by one pivot and finitely many integral horizontal forms.
Any lattice containing the pivot dlog and the horizontal forms contains all the test dlogs. -/
public lemma pivot (O : ValuationSubring K) (s : Set K) (t : K) (ht : t ≠ 0)
    (Q : Finset K[X])
    (hQ : ∀ q ∈ Q, q.Monic ∧ ∀ n, q.coeff n ∈ Algebra.adjoin ℚ s) :
    ∃ p : K[X], p.Monic ∧ 1 ≤ p.natDegree ∧ (∀ n, p.coeff n ∈ Algebra.adjoin ℚ s) ∧
      ∃ R : Finset Ω[K⁄ℚ],
        (R : Set Ω[K⁄ℚ]) ⊆ logLattice ℚ O ∧ (R : Set Ω[K⁄ℚ]) ⊆ dSpan ℚ s ∧
        ∀ L : Submodule O Ω[K⁄ℚ], (R : Set Ω[K⁄ℚ]) ⊆ L → dlog ℚ (p.eval t) ∈ L →
          ∀ q ∈ Q, dlog ℚ (q.eval t) ∈ L := by
  classical
  obtain ⟨p, hp, hmax⟩ := (insert X Q).exists_max_image
    (fun q => O.valuation (vert t q)) (Finset.insert_nonempty ..)
  have hv : 0 < O.valuation (vert t p) :=
    lt_of_lt_of_le (O.valuation.pos_iff.mpr (by simp [vert, ht]))
      (hmax X (Finset.mem_insert_self ..))
  have hv' := O.valuation.pos_iff.mp hv
  have hd : derivative p ≠ 0 := fun h => hv' (by simp [vert, h])
  have hgood : p.Monic ∧ ∀ n, p.coeff n ∈ Algebra.adjoin ℚ s := by
    rcases Finset.mem_insert.mp hp with e | h
    · rw [e]
      exact ⟨monic_X, fun n => by rw [coeff_X]; split <;> simp⟩
    · exact hQ p h
  let a (q : K[X]) := vert t q / vert t p
  let r (q : K[X]) := dlog ℚ (q.eval t) - a q • dlog ℚ (p.eval t)
  have ha (q) (hq : q ∈ Q) : a q ∈ O := by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hv]
    exact hmax q (Finset.mem_insert_of_mem hq)
  refine ⟨p, hgood.1, Nat.pos_of_ne_zero (derivative_ne_zero.mp hd), hgood.2,
    Q.image r, ?_, ?_, ?_⟩
  · intro ω hω
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hω
    exact sub_mem (dlog_mem ℚ O _)
      ((logLattice ℚ O).smul_mem ⟨_, ha q hq⟩ (dlog_mem ℚ O _))
  · intro ω hω
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hω
    have h := sub_mem (vert_spec s q (hQ q hq).2 t)
      ((dSpan ℚ s).smul_mem (a q) (vert_spec s p hgood.2 t))
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ hv', sub_sub_sub_cancel_right] at h
    exact h
  · intro L hR hpL q hq
    exact (L.sub_mem_iff_left (L.smul_mem ⟨_, ha q hq⟩ hpL)).mp
      (hR (Finset.mem_image_of_mem r hq))

end AbcDConjecture.Vojta.Unbounded.Switch.ValuativeDomination
