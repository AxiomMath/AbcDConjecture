/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Decoder.GroupDefs
public import AbcDConjecture.ABC.Transport.Core
public import AbcDConjecture.Transcendence.Shared.MvPolynomial.Hasse
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.JetIndex
public import AbcDConjecture.Vojta.Unbounded.LinearForms.Central.TaylorMatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Int.Cast.Lemmas
import AbcDConjecture.ABC.Decoder.Group
import AbcDConjecture.ABC.Transport.EvenFibers
import AbcDConjecture.ABC.Transport.Match
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Encoding on a grid

Overlay a translate of the encoding polynomial at each grid node, with independent
multiplicities. Increasing the multiplicity at one node realizes the prescribed central
translation there. This matches the motions at that node, except when the multiplicity wraps
around.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms.Central

open MvPolynomial AbcDConjecture.ABC.Decoder AbcDConjecture.ABC.Transport

variable {s r d m M : ℕ}

/-- Grid of `m^r` nodes. -/
abbrev Node (r m : ℕ) := Fin r → Fin m

/-- A grid point over a specified ring. -/
def point (R : Type) [CommRing R] (j : Node r m) : Fin r → R :=
  fun i => (j i).val

/-- Multiplicities, up to and including `M`. -/
abbrev Color (r m M : ℕ) := Node r m → Fin (M + 1)

/-- A prescribed constant jet at `a`. -/
def Jet (s : ℕ) (f : MvPolynomial (Fin r) ℤ) {R : Type} [CommRing R]
    (a : Fin r → R) (y : R) : Prop :=
  ∀ u : Multi r, u.degree < s →
    eval₂Hom (Int.castRingHom R) a (hasse u f) = if u = 0 then y else 0

/-- Overlay translated copies of the encoding polynomial. -/
def paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) : MvPolynomial (Fin r) ℤ :=
  ∑ j : Node r m, (c j).val • translate (-point ℤ j) f

theorem degree_paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) :
    (paint f c).totalDegree ≤ f.totalDegree :=
  totalDegree_finsetSum_le fun _ _ =>
    (totalDegree_smul_le ..).trans (totalDegree_translate_le ..)

private theorem exists_turn (f : MvPolynomial (Fin r) ℤ) (j : Node r m) :
    ∃ e : Equiv.Perm (Color r m M), ∀ c, c j ≠ Fin.last M →
      paint f (e c) = paint f c + translate (-point ℤ j) f := by
  let e : Equiv.Perm (Color r m M) :=
    Equiv.piCongrRight fun k => if k = j then finRotate _ else Equiv.refl _
  refine ⟨e, fun c h => ?_⟩
  have val (k) : (e c k).val = (c k).val + if k = j then 1 else 0 := by
    by_cases hk : k = j <;> simp only [e, Equiv.piCongrRight_apply, Pi.map]
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl]
      exact coe_finRotate_of_ne_last h
    · simp [hk]
  simp only [paint, val, add_smul, Finset.sum_add_distrib]
  simp [ite_smul]

variable {f : MvPolynomial (Fin r) ℤ}
variable {R : Type} [CommRing R] {a : Fin r → R} {y : R}

theorem Jet.translate (jet : Jet s f a y) (j : Node r m) :
    Jet s (translate (-point ℤ j) f) (a + point R j) y := by
  intro u hu
  have eq : Int.castRingHom R ∘ (-point ℤ j) + (a + point R j) = a := by
    ext; simp [point]
  rw [hasse_translate, eval₂Hom_translate, eq, jet _ hu]

private theorem wraparound (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M + 1 : ℝ)) :
    (Nat.card {c : Color r m M // c j = Fin.last M} : ℝ) ≤
      δ * Fintype.card (Color r m M) := by
  have even : EvenFibers (fun c : Color r m M => c j) :=
    EvenFibers.of_prod (Equiv.piSplitAt j _) fun _ => rfl
  rw [← even.card_mul (Fin.last M), Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h

/-- Match the two lists at a fixed shifted node. -/
theorem JetIndex.motion_match [NeZero d] (J : JetIndex s r d) (jet : Jet s f a y)
    (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M + 1 : ℝ)) :
    Match (fun c : Color r m M => J.motion (paint f c) (a + point R j))
      (fun c => central d y * J.motion (paint f c) (a + point R j)) δ := by
  obtain ⟨e, he⟩ := exists_turn (M := M) f j
  refine Match.symm ⟨e, le_trans (Nat.cast_le.mpr ?_) (wraparound j h)⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro c hne
  by_contra hc
  dsimp only at hne
  rw [he c hc, J.motion_add _ _ (jet.translate j), central_comm] at hne
  exact hne rfl

end AbcDConjecture.Vojta.Unbounded.LinearForms.Central
