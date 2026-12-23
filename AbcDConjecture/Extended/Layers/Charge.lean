/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Extended.Layers.Count
public import AbcDConjecture.Extended.Layers.OrderLayer
public import Mathlib.Order.Filter.Cofinite
import AbcDConjecture.Arithmetic.Relation
import AbcDConjecture.Extended.Layers.AffineWeight
import AbcDConjecture.Extended.Layers.Contact
import AbcDConjecture.Extended.Layers.LogInteger
import AbcDConjecture.Extended.Weights
import AbcDConjecture.Transcendence.Arith.Adelic.Basic
import AbcDConjecture.Transcendence.Arith.Adelic.Defs
import AbcDConjecture.Transcendence.Basic
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Ring.RingNF

/-! # Bounding the summed layer counts in inequality (8) -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith Filter
open Vojta.Unbounded.Four Vojta.Unbounded.Four.CurveHeight

private noncomputable def chargeAt {F : Type} [Field F] [Algebra qbar F]
    (S : Finset (Place qbar F)) (Q : Place qbar F) (v : Emb qbar) : ℝ :=
  min (v.base.elim 0 (fun p ↦ Real.log p.val)) (∑ R ∈ S, detector R Q v)

private lemma chargeAt_nonneg {F : Type} [Field F] [Algebra qbar F]
    (S : Finset (Place qbar F)) (Q : Place qbar F) (v : Emb qbar) :
    0 ≤ chargeAt S Q v := by
  apply le_min
  · cases v.base with
    | none => exact le_rfl
    | some p => exact p.prop.log_pos.le
  · exact Finset.sum_nonneg (fun R _ ↦ le_max_left _ _)

private lemma affine_orders_of_contact {F : Type} [Field F] [Algebra qbar F] {n : ℕ}
    {x : Fin (n + 1) → F} {a : Fin (n + 1) → ℤ} (ha : ∀ i, a i ≠ 0)
    {Q R : Place qbar F} {p : Nat.Primes} {v : Emb qbar} (hv : v.base = some p)
    (hr : ∀ i, Q.res (x i) = algebraMap ℚ qbar ((a i : ℚ) / (a 0 : ℚ)))
    {k : ℕ} (hloc : ∀ i, ld (x i) Q v = -(R.ord (x i) : ℝ) * ((k : ℝ) * Real.log p.val)) :
    ∀ i, ((a i).natAbs.factorization p.val : ℤ) =
      (k : ℤ) * R.ord (x i) + ((a 0).natAbs.factorization p.val : ℤ) := by
  intro i
  have hquot : ld (x i) Q v =
      -(↑((a i).natAbs.factorization p.val) : ℝ) * Real.log p.val -
        (-(↑((a 0).natAbs.factorization p.val) : ℝ) * Real.log p.val) := by
    rw [ld, hr i, map_div₀, map_intCast, map_intCast, map_div₀,
      Real.log_div (v.abv.pos (Int.cast_ne_zero.mpr (ha i))).ne'
        (v.abv.pos (Int.cast_ne_zero.mpr (ha 0))).ne',
      log_abv_intCast _ (ha i) p v hv, log_abv_intCast _ (ha 0) p v hv]
  -- Compare the two logarithmic expansions before casting the equality back to signed orders.
  have hreal : (↑((a i).natAbs.factorization p.val) : ℝ) =
      (k : ℝ) * (R.ord (x i) : ℝ) + (↑((a 0).natAbs.factorization p.val) : ℝ) := by
    apply mul_right_cancel₀ p.prop.log_pos.ne'
    calc
      _ = (↑((a 0).natAbs.factorization p.val) : ℝ) * Real.log p.val - ld (x i) Q v := by
        rw [hquot]
        ring
      _ = _ := by rw [hloc i]; ring
  exact_mod_cast hreal

private lemma good_prime_charge {F : Type} [Field F] [Algebra qbar F] {n T : ℕ}
    {x : Fin (n + 1) → F} {a : Fin (n + 1) → ℤ} (ha : ∀ i, a i ≠ 0)
    {Q : Place qbar F} {p : Nat.Primes} {v : Emb qbar} (hv : v.base = some p)
    (hr : ∀ i, Q.res (x i) = algebraMap ℚ qbar ((a i : ℚ) / (a 0 : ℚ)))
    {U : Finset (Place qbar F)}
    (hU : ∀ j R, R ∈ orderLayer (k := qbar) x j ↔
      R ∈ U ∧ j < weight (fun i ↦ R.ord (x i)))
    (hstep : ∀ R ∈ U, ∃ k : ℕ, detector R Q v = (k : ℝ) * Real.log p.val)
    (hsep : ∀ R ∈ U, ∀ R' ∈ U, R ≠ R' → min (detector R Q v) (detector R' Q v) = 0)
    (hexp : ∀ i, ld (x i) Q v = -∑ R ∈ U, (R.ord (x i) : ℝ) * detector R Q v) :
    (∑ j : Fin T, chargeAt (orderLayer (k := qbar) x j.val) Q v) ≤
      (primeWeight a p.val : ℝ) * Real.log p.val := by
  classical
  have hlog := p.prop.log_pos
  have hsub (j : ℕ) : orderLayer (k := qbar) x j ⊆ U := fun R hR ↦ ((hU j R).mp hR).1
  by_cases hactive : ∃ R ∈ U, detector R Q v ≠ 0
  · obtain ⟨R, hR, hR0⟩ := hactive
    obtain ⟨k, hk⟩ := hstep R hR
    have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h ↦ hR0 (by simp [hk, h]))
    have hother (R' : Place qbar F) (hR' : R' ∈ U) (hne : R' ≠ R) :
        detector R' Q v = 0 := by
      rcases min_eq_iff.mp (hsep R' hR' R hR hne) with h | h
      · exact h.1
      · exact (hR0 h.1).elim
    have hloc i : ld (x i) Q v = -(R.ord (x i) : ℝ) * ((k : ℝ) * Real.log p.val) := by
      rw [hexp i, Finset.sum_eq_single_of_mem R hR, hk, neg_mul]
      intro R' hR' hne
      rw [hother R' hR' hne, mul_zero]
    let E := weight (fun i ↦ R.ord (x i))
    have hE : E ≤ primeWeight a p.val := by
      unfold primeWeight
      rw [funext (affine_orders_of_contact ha hv hr hloc)]
      exact weight_le_affine _ _ k hkpos
    have hcap : Real.log p.val ≤ detector R Q v := by
      rw [hk]
      calc
        Real.log p.val = 1 * Real.log p.val := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hkpos) hlog.le
    have hcharge (j : Fin T) :
        chargeAt (orderLayer (k := qbar) x j.val) Q v =
          if j.val < E then Real.log p.val else 0 := by
      have hmem : R ∈ orderLayer (k := qbar) x j.val ↔ j.val < E := by
        exact (hU j.val R).trans ⟨And.right, fun hj ↦ ⟨hR, hj⟩⟩
      simp only [chargeAt, hv, Option.elim_some, ← hmem]
      split_ifs with hj
      · rw [Finset.sum_eq_single_of_mem R hj, min_eq_left hcap]
        exact fun R' hR' hne ↦ hother R' (hsub _ hR') hne
      · have hs : (∑ R' ∈ orderLayer (k := qbar) x j.val, detector R' Q v) = 0 :=
          Finset.sum_eq_zero (fun R' hR' ↦ hother R' (hsub _ hR') (fun h ↦ hj (h ▸ hR')))
        rw [hs, min_eq_right hlog.le]
    rw [Finset.sum_congr rfl (fun j _ ↦ hcharge j)]
    calc
      _ = ∑ _j ∈ (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.val < E), Real.log p.val :=
        (Finset.sum_filter _ _).symm
      _ = (↑(min T E) : ℝ) * Real.log p.val := by
        rw [Finset.sum_const, Fin.card_filter_val_lt, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (min_le_right T E).trans hE) hlog.le
  · have hs (j : Fin T) : (∑ R ∈ orderLayer (k := qbar) x j.val, detector R Q v) = 0 :=
      Finset.sum_eq_zero (fun R hR ↦ not_ne_iff.mp (fun h ↦ hactive ⟨R, hsub _ hR, h⟩))
    simp only [chargeAt, hv, Option.elim_some, hs, min_eq_right hlog.le, Finset.sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hlog.le

private lemma primeWeight_zero_outside {n : ℕ} {a : Fin (n + 1) → ℤ}
    (ha : ∀ i, a i ≠ 0) (p : Nat.Primes)
    (hp : p.val ∉ (∏ i, (a i).natAbs).primeFactors) : primeWeight a p.val = 0 := by
  have hprod : (∏ i, (a i).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Int.natAbs_ne_zero.mpr (ha i))
  have hzero (i) : (a i).natAbs.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hi ↦ hp (p.prop.mem_primeFactors
      (hi.trans (Finset.dvd_prod_of_mem (fun j ↦ (a j).natAbs) (Finset.mem_univ i))) hprod)
  simp only [primeWeight, hzero, Nat.cast_zero, weight, Function.comp_apply, sub_self,
    Int.toNat_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j _
  exact Nat.eq_zero_of_le_zero
    (Finset.inf'_le (fun i : Fin (j.val + 1) ↦ i.val) (Finset.mem_univ 0))

private lemma log_weightedRadical_zero {n : ℕ} (a : Fin (n + 1) → ℤ) :
    Real.log (weightedRadical 0 a : ℝ) =
      ∑ p ∈ (∏ i, (a i).natAbs).primeFactors, (primeWeight a p : ℝ) * Real.log p := by
  rw [weightedRadical, Nat.cast_prod, Real.log_prod]
  · simp only [zero_max, Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)

/-- A finite sum of costs, each carried by the embeddings above one rational prime. -/
private noncomputable def primeCost (S : Finset ℕ) (c : ℕ → ℝ) (v : Emb qbar) : ℝ :=
  ∑ p ∈ S, v.base.elim 0 (fun q ↦ if q.val = p then c p else 0)

private lemma primeCost_at {S : Finset ℕ} {c : ℕ → ℝ} {v : Emb qbar} {p : Nat.Primes}
    (hv : v.base = some p) : primeCost S c v = if p.val ∈ S then c p.val else 0 := by
  simp only [primeCost, hv, Option.elim_some, Finset.sum_ite_eq]

private lemma prime_indicator_supported (q : Nat.Primes) (c : ℝ) (v : Emb qbar)
    (hv : v.base ≠ some q) : v.base.elim 0 (fun r ↦ if r.val = q.val then c else 0) = 0 := by
  cases hb : v.base with
  | none => rfl
  | some r =>
    exact ite_eq_right (fun h ↦ hv (hb.trans (congrArg some (Subtype.ext h))))

private lemma light_primeCost (S : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ p ∈ S, p.Prime) : Emb.light (primeCost S c) := by
  apply Emb.light_sum
  intro p hp
  let q : Nat.Primes := ⟨p, hs p hp⟩
  apply Emb.light_of_supported (some q) |c p|
  · intro v
    cases v.base <;> simp only [Option.elim_none, Option.elim_some]
    · simpa only [abs_zero] using abs_nonneg (c p)
    · split_ifs <;> simp
  · exact prime_indicator_supported q (c p)

private lemma mean_primeCost (S : Finset ℕ) (c : ℕ → ℝ) (hs : ∀ p ∈ S, p.Prime) :
    Emb.mean qbar (primeCost S c) = ∑ p ∈ S, c p := by
  unfold primeCost
  rw [Emb.mean_sum]
  refine Finset.sum_congr rfl (fun p hp ↦ ?_)
  let q : Nat.Primes := ⟨p, hs p hp⟩
  rw [Emb.mean_eq_of_supported (some q) (prime_indicator_supported q (c p))]
  change Emb.localMean qbar (some q) (fun _ ↦ if q.val = p then c p else 0) = c p
  rw [ite_eq_left (show q.val = p from rfl), Emb.localMean_const]

/-- For inequality (8), the total layer count at rational evaluations is at most the logarithm
of the weighted radical, up to a constant from finitely many small or ramified rational primes. -/
public theorem layer_charge {F : Type} [Field F]
    [Algebra qbar F] [IsCurve qbar F] {n : ℕ} (x : Fin (n + 1) → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin qbar (Set.range x) = ⊤) (T : ℕ) :
    ∃ C : ℝ, ∀ᶠ Q : Place qbar F in cofinite, ∀ a : Fin (n + 1) → ℤ,
      IsPrimitiveRelation Finset.univ a →
      (∀ i, Q.res (x i) = algebraMap ℚ qbar ((a i : ℚ) / (a 0 : ℚ))) →
        (∑ j : Fin T, layerCount (orderLayer (k := qbar) x j.val) Q) ≤
          Real.log (weightedRadical 0 a : ℝ) + C := by
  classical
  let U : Finset (Place qbar F) := Finset.univ.biUnion (fun i ↦ (divs (k := qbar) (x i)).support)
  have hU (j : ℕ) (R : Place qbar F) : R ∈ orderLayer (k := qbar) x j ↔
      R ∈ U ∧ j < weight (fun i ↦ R.ord (x i)) := Finset.mem_filter
  obtain ⟨B, hB⟩ := contact_expansion (Set.range x) hgen x hx U
    (fun i R hR ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hR⟩)
  let bad := Nat.primesLE B
  let badCost (p : ℕ) := (T : ℝ) * Real.log p
  refine ⟨∑ p ∈ bad, badCost p, ?_⟩
  filter_upwards [hB] with Q hQ a ha hr
  have ha0 i := ha.1 i (Finset.mem_univ i)
  have hrat : ∀ z ∈ Set.range x, Q.res z ∈ (⊥ : IntermediateField ℚ qbar) := by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.mem_bot.mpr ⟨_, (hr i).symm⟩
  let good := (∏ i, (a i).natAbs).primeFactors
  let goodCost (p : ℕ) := (primeWeight a p : ℝ) * Real.log p
  let f (v : Emb qbar) := ∑ j : Fin T, chargeAt (orderLayer (k := qbar) x j.val) Q v
  let g (v : Emb qbar) := primeCost good goodCost v + primeCost bad badCost v
  have hf (v : Emb qbar) : 0 ≤ f v := Finset.sum_nonneg (fun _ _ ↦ chargeAt_nonneg _ _ _)
  have hgoodPrime (p) (hp : p ∈ good) : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hbadPrime (p) (hp : p ∈ bad) : p.Prime := Nat.prime_of_mem_primesLE hp
  -- The finite prime indicators dominate the layer sum and justify monotonicity of the mean.
  have hg : Emb.light g :=
    (light_primeCost good goodCost hgoodPrime).add (light_primeCost bad badCost hbadPrime)
  have hle (v : Emb qbar) : f v ≤ g v := by
    cases hv : v.base with
    | none =>
      have hz (j : Fin T) : chargeAt (orderLayer (k := qbar) x j.val) Q v = 0 := by
        refine le_antisymm ?_ (chargeAt_nonneg _ _ _)
        simpa only [chargeAt, hv, Option.elim_none] using
          (min_le_left (0 : ℝ) (∑ R ∈ orderLayer (k := qbar) x j.val, detector R Q v))
      simp [f, g, primeCost, hv, hz]
    | some p =>
      change f v ≤ primeCost good goodCost v + primeCost bad badCost v
      rw [primeCost_at hv, primeCost_at hv]
      have hlog := p.prop.log_pos.le
      by_cases hp : B < p.val
      · have hnb : p.val ∉ bad := fun h ↦ hp.not_ge (Nat.mem_primesLE.mp h).1
        rw [ite_eq_right hnb, add_zero]
        obtain ⟨hstep, hsep, hexp⟩ := hQ hrat p v hp hv
        have hc : f v ≤ goodCost p.val := good_prime_charge ha0 hv hr hU hstep hsep hexp
        by_cases hm : p.val ∈ good
        · rwa [ite_eq_left hm]
        · rw [ite_eq_right hm]
          simpa [goodCost, primeWeight_zero_outside ha0 p hm] using hc
      · have hpb : p.val ∈ bad := Nat.mem_primesLE.mpr ⟨le_of_not_gt hp, p.prop⟩
        rw [ite_eq_left hpb]
        have hb : f v ≤ badCost p.val := by
          calc
            f v ≤ ∑ _j : Fin T, Real.log p.val :=
              Finset.sum_le_sum (fun j _ ↦ by
                change chargeAt (orderLayer (k := qbar) x j.val) Q v ≤ _
                rw [chargeAt, hv]
                exact min_le_left _ _)
            _ = badCost p.val := by simp [badCost, nsmul_eq_mul]
        apply hb.trans (le_add_of_nonneg_left ?_)
        split_ifs
        · exact mul_nonneg (Nat.cast_nonneg _) hlog
        · exact le_rfl
  change (∑ j : Fin T, Emb.mean qbar (chargeAt (orderLayer (k := qbar) x j.val) Q)) ≤ _
  rw [← Emb.mean_sum]
  calc
    Emb.mean qbar f ≤ Emb.mean qbar g := Emb.mean_mono (hg.of_nonneg_of_le hf hle) hg hle
    _ = _ := by
      change Emb.mean qbar (fun v ↦ primeCost good goodCost v + primeCost bad badCost v) = _
      rw [Emb.mean_add, mean_primeCost good goodCost hgoodPrime,
        mean_primeCost bad badCost hbadPrime, log_weightedRadical_zero]

end AbcDConjecture.Extended
