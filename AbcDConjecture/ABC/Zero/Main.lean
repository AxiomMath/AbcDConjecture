/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ABC.Witt.Defs
public import AbcDConjecture.ABC.Witt.Vec
public import AbcDConjecture.ABC.Zero.Eliminate
public import AbcDConjecture.ABC.Zero.Statement
public import Mathlib.FieldTheory.Perfect
import AbcDConjecture.ABC.Witt.Determinant
import AbcDConjecture.ABC.Witt.Eval
import AbcDConjecture.ABC.Witt.WeightsBasic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Projection of high-index points to the base slots

Over a perfect field of sufficiently large characteristic `p`, let a nonzero polynomial on
length-`s` Witt variables have weighted degree at most `a * p^(s-1)`, with `s ≥ 1`. The base
coordinates of all points of index at least `p^(s-1)` lie on a nonzero ordinary polynomial of
bounded degree (`projection`). With one Witt variable, the number of distinct bases is at most
`(8 * a) ^ (2 ^ s)` (`badBound`).

## Invariant derivatives and descent in weight

Slot `k` has weight `p^k`. Index at a point is the minimum weight of a monomial after translation
by that point. Invariant derivatives from Witt translation commute. Their weight gives the drop in
the degree bound and an upper bound on index loss.

A tangent derivation iterated `p` times equals the tangent derivation for the next slot, when one
exists. The `p`th power of a translation difference is the difference for translation by `p` times
the pulse. That multiple is a pulse in the next slot, with value raised to the `p`th power. A
polynomial killed by all base tangents is a `p`th power, since they generate the higher tangents by
iteration and the tangents give a frame at zero.

At level `k > 0`, write the tangent `Q` as the `p`-fold iterate of a tangent `D` one slot below.
The `D`-Wronskian of the nonzero iterates `Q^[j] f` is killed by `Q`. If this Wronskian vanished,
all higher derivative rows would share a common annihilator. The rows in orders divisible by `p`
give an invertible triangular matrix over the fraction field, ruling out such an annihilator. The
degree controls the number of columns; the first column preserves the original index bound up to a
loss of order `p^(k-1)`.

After eliminating all level-`k` tangents, the index is at least `p^k/2` for sufficiently large `p`.
Raising to the power `2 * (b + 1)`, where `b` is the number of Witt variables, absorbs the index
loss of repeatedly applying the base tangents while keeping the polynomial nonzero. Taking a `p`th
root gives a polynomial of degree at most `rise b a * p^(k-1)` and index at least `p^(k-1)`. At
level zero only the base variables occur. The characteristic threshold is uniform in the
coefficients, even when they vary with `p`.
-/

public section
namespace AbcDConjecture.ABC.Zero
open AbcDConjecture.ABC.Witt Filter MvPolynomial

variable {σ K : Type*} [Fintype σ] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]

private theorem le_jump_iter (n a : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))

theorem le_rise_iter (b n a : ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega

/-- Iterate the descent. -/
theorem project {S : Set (σ → W p s K)} {f : WP σ s K}
    (k a : ℕ) (hk : k < s) (ha : (rise (Fintype.card σ))^[k] a < p)
    (hf : Good S (a * (p : ℝ) ^ k) ((p : ℝ) ^ k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S, eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g, fun h => hf.ne (by rw [h, map_zero]), (deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift, waeval, aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q, hq⟩ := descend (k := ⟨_, hk⟩) (l := ⟨k, by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq

/-- Projection lemma, with our constants and hypotheses. -/
theorem projection : Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn, hd, fun _ h => h⟩

private theorem rise_one (a : ℕ) : 8 * rise 1 a ≤ (8 * a) ^ 2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise, Function.iterate_one, jump]
    calc 8 * (2 * (1 + 1) * (((n + 1) + 1) * (n + 1)))
      _ ≤ 8 * (2 * (1 + 1) * (((n + 1) + (n + 1)) * (n + 1))) := by
        gcongr
        omega
      _ = _ := by ring

private theorem rise_iter_one (a k : ℕ) :
    8 * (rise 1)^[k] a ≤ (8 * a) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ 2, pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)

omit [Fintype σ] in
private theorem root_bound [Unique σ] (f : MvPolynomial σ K) (hn : f ≠ 0) :
    ∃ T : Finset K, T.card ≤ f.totalDegree ∧
      ∀ x : σ → K, eval x f = 0 → x default ∈ T := by
  classical
  let g := uniqueAlgEquiv K σ f
  have h : g ≠ 0 := map_ne_zero_iff _ (uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx

/-- Uniform bound on bad bases for a single Witt variable. -/
theorem badBound : BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g, hg, dg, hz⟩ := hp f hn hd
  obtain ⟨T, hT, hroot⟩ := root_bound g hg
  refine ⟨T, hT.trans (dg.trans ?_), fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0 : ℕ) rfl)
  rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
  have h : ∀ a, a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)

end AbcDConjecture.ABC.Zero
