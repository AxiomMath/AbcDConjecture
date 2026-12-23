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
public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.DivisorHeight
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import AbcDConjecture.Vojta.Unbounded.Four.MarkedDivisor
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.Filter.Cofinite
import AbcDConjecture.Extended.Layers.Contact
import AbcDConjecture.Transcendence.Arith.Adelic.Basic
import AbcDConjecture.Transcendence.Arith.Adelic.Defs
import AbcDConjecture.Transcendence.Arith.Place.Defs
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.Evaluation
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.LocalSlopes
import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Divisor
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import AbcDConjecture.Vojta.Unbounded.LocalRadical
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-! # Extra-mark heights in the layer bound for Theorem 2 -/

namespace AbcDConjecture.Extended

open Transcendence (qbar)
open Transcendence.Arith Filter
open Vojta.Geometry.ArithmeticJacobian
open Vojta.Unbounded Vojta.Unbounded.Four Vojta.Unbounded.Four.CurveHeight

private lemma loc_point {F : Type} [Field F] [Algebra qbar F] (R Q : Place qbar F) :
    loc Q (Finsupp.single R 1) = detector R Q := by
  rw [loc, Finsupp.liftAddHom_apply_single]
  exact one_smul ℤ _

private lemma detector_le_loc {F : Type} [Field F] [Algebra qbar F] (R Q : Place qbar F)
    {V : Divisor qbar F} (hV : 0 ≤ V) (hR : R ∈ V.support) (v : Emb qbar) :
    detector R Q v ≤ loc Q V v := by
  classical
  have hle : Finsupp.single R 1 ≤ V := by
    intro P
    by_cases h : P = R
    · subst P
      rw [Finsupp.single_eq_same]
      have hpos : 0 < V R := lt_of_le_of_ne' (hV R) (Finsupp.mem_support_iff.mp hR)
      exact Int.add_one_le_iff.mpr hpos
    · rw [Finsupp.single_eq_of_ne h]
      exact hV P
  have h := loc_nonneg Q (sub_nonneg.mpr hle) v
  rw [map_sub, Pi.sub_apply, loc_point] at h
  exact sub_nonneg.mp h

private lemma light_small_primes (B : ℕ) :
    Emb.light (fun v : Emb qbar ↦ v.base.elim 0
      (fun p ↦ if p.val ≤ B then Real.log p.val else 0)) := by
  classical
  have hp : {p : Nat.Primes | p.val ≤ B}.Finite :=
    (Set.finite_Iic B).preimage Subtype.val_injective.injOn
  refine Emb.light.comp_base (g := fun q ↦ q.elim 0
    (fun p ↦ if p.val ≤ B then Real.log p.val else 0)) ?_
  apply summable_of_ne_finset_zero (s := (hp.image some).toFinset)
  intro q hq
  cases q with
  | none => rfl
  | some p =>
    have h : ¬ p.val ≤ B := fun hp' ↦ hq ((Set.Finite.mem_toFinset _).mpr ⟨p, hp', rfl⟩)
    exact ite_eq_right h

/-- For the single-layer bound leading to inequality (8), the tuple's logarithmic radical in a
fixed field containing the auxiliary evaluations is covered by the reduced layer and by the full
height of the extra marks. -/
public theorem extra_charge {F ι : Type} [Field F]
    [Algebra qbar F] [IsCurve qbar F] [Finite ι] [Nonempty ι]
    (X : Set F) (hX : IntermediateField.adjoin qbar X = ⊤) (t : ι → F) (ht : ∀ i, t i ≠ 0)
    (S : Finset (Place qbar F)) (V : Divisor qbar F) (hV : 0 ≤ V)
    (hm : marks qbar t ⊆ (S : Set (Place qbar F)) ∪ V.support) :
    ∃ (K : IntermediateField ℚ qbar) (_ : NumberField K) (C : ℝ),
      ∀ᶠ Q : Place qbar F in cofinite, (∀ f ∈ X, Q.res f ∈ (⊥ : IntermediateField ℚ qbar)) →
        (∀ i, Q.res (t i) ∈ K) ∧ (∀ i, Q.res (t i) ≠ 0) ∧
        rad K (Q.res ∘ t) ≤ layerCount S Q + divHt Q V + C := by
  classical
  let := Fintype.ofFinite ι
  let : DivisorTheory.{0, 0} qbar := FunctionField.divisorTheory
  let : RiemannRochBounds.{0, 0} qbar := FunctionField.weakRR
  obtain ⟨K, hK, hmem⟩ := CurveHeight.res_mem X hX (Finset.univ.image t)
  let := hK
  let U := S ∪ V.support ∪ Finset.univ.biUnion (fun i ↦ (divs (k := qbar) (t i)).support)
  have hU (i : ι) : (divs (k := qbar) (t i)).support ⊆ U :=
    fun R hR ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hR⟩)
  obtain ⟨B, hcontact⟩ := contact_expansion X hX t ht U hU
  let err (v : Emb qbar) : ℝ := v.base.elim 0 (fun p ↦ if p.val ≤ B then Real.log p.val else 0)
  refine ⟨K, hK, Emb.mean qbar err, ?_⟩
  have hnz : ∀ᶠ Q : Place qbar F in cofinite, ∀ i, Q.res (t i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (ht i)
  filter_upwards [hmem, hnz, hcontact] with Q hQ h0 hcontact hrat
  have hKt (i : ι) : Q.res (t i) ∈ K := hQ K le_rfl
    (fun f hf ↦ (show (⊥ : IntermediateField ℚ qbar) ≤ K from bot_le) (hrat f hf))
    _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
  refine ⟨hKt, h0, ?_⟩
  let y (i : ι) : K := ⟨Q.res (t i), hKt i⟩
  let w (v : Emb qbar) := (v.comap K.val.toRingHom).place
  have hy (v : Emb qbar) (i : ι) : (w v).abv (y i) = v.abv (Q.res (t i)) := by
    dsimp only [w]
    rw [Emb.place_abv, Emb.abv_comap]
    rfl
  let count (v : Emb qbar) : ℝ :=
    min (v.base.elim 0 (fun p ↦ Real.log p.val)) (∑ R ∈ S, detector R Q v)
  have hdet (R : Place qbar F) (v : Emb qbar) : 0 ≤ detector R Q v := le_max_left _ _
  have hlog (p : Nat.Primes) : 0 ≤ Real.log (p.val : ℝ) :=
    Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
  have hcount (v : Emb qbar) : 0 ≤ count v := by
    refine le_min ?_ (Finset.sum_nonneg fun R _ ↦ hdet R v)
    cases v.base with
    | none => exact le_rfl
    | some p => exact hlog p
  have hloc (v : Emb qbar) : 0 ≤ loc Q V v := loc_nonneg Q hV v
  have herr (v : Emb qbar) : 0 ≤ err v := by
    cases hv : v.base with
    | none => simp [err, hv]
    | some p =>
      simp only [err, hv, Option.elim_some]
      split
      · exact hlog p
      · exact le_rfl
  -- Bound the charge locally before taking its adelic mean.
  have hlocal (v : Emb qbar) : localRad y (w v) ≤ count v + loc Q V v + err v := by
    have hnonneg : 0 ≤ count v + loc Q V v + err v :=
      add_nonneg (add_nonneg (hcount v) (hloc v)) (herr v)
    have hw : (w v).base = v.base := by simp [w]
    cases hv : v.base with
    | none =>
      have hw' := hw.trans hv
      cases he : w v with
      | inf z => simpa only [localRad_inf] using hnonneg
      | fin z => rw [he] at hw'; cases hw'
    | some p =>
      have hbound : localRad y (w v) ≤ Real.log p.val := by
        unfold localRad
        split
        · exact hlog p
        have hw' := hw.trans hv
        cases he : w v with
        | inf z => rw [he] at hw'; cases hw'
        | fin z =>
          rw [he] at hw'
          have hz : z.resPrime = p := Option.some.inj hw'
          exact (le_add_of_nonneg_left (ram_nonneg (.fin z))).trans_eq
            ((ram_add_step z).trans (congrArg (fun q : Nat.Primes ↦ Real.log q.val) hz))
      by_cases hp : B < p.val
      · by_cases habv : ∀ i j, (w v).abv (y i) = (w v).abv (y j)
        · rwa [localRad_eq_zero habv]
        obtain ⟨i, hi⟩ := not_forall.mp habv
        obtain ⟨j, hij⟩ := not_forall.mp hi
        rw [hy v i, hy v j] at hij
        have hld : ld (t i) Q v ≠ ld (t j) Q v := fun h ↦
          hij (Real.log_injOn_pos (v.abv.pos (h0 i)) (v.abv.pos (h0 j)) h)
        obtain ⟨hstep, _, hexp⟩ := hcontact hrat p v hp hv
        -- If every active detector had equal coordinate orders, the expansions would agree.
        obtain ⟨R, hRU, hpos, hmark⟩ : ∃ R ∈ U, 0 < detector R Q v ∧ R ∈ marks qbar t := by
          by_contra h
          apply hld
          rw [hexp i, hexp j]
          congr 1
          apply Finset.sum_congr rfl
          intro R hRU
          by_cases hd : 0 < detector R Q v
          · have e : R.ord (t i) = R.ord (t j) := by
              by_contra hne
              exact h ⟨R, hRU, hd, i, j, hne⟩
            rw [e]
          · rw [le_antisymm (le_of_not_gt hd) (hdet R v), mul_zero, mul_zero]
        obtain ⟨n, hn⟩ := hstep R hRU
        have hn1 : (1 : ℝ) ≤ n := by
          have hn0 : n ≠ 0 := fun h ↦ by simp [hn, h] at hpos
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hlogR : Real.log p.val ≤ detector R Q v := by
          rw [hn]
          exact le_mul_of_one_le_left (hlog p) hn1
        rcases hm hmark with hRS | hRV
        · have hs : detector R Q v ≤ ∑ R' ∈ S, detector R' Q v :=
            Finset.single_le_sum (fun R' _ ↦ hdet R' v) hRS
          have hc : Real.log p.val ≤ count v := by
            simp only [count, hv, Option.elim_some]
            exact le_min le_rfl (hlogR.trans hs)
          exact hbound.trans ((hc.trans (le_add_of_nonneg_right (hloc v))).trans
            (le_add_of_nonneg_right (herr v)))
        · have hV' := hlogR.trans (detector_le_loc R Q hV hRV v)
          exact hbound.trans ((hV'.trans (le_add_of_nonneg_left (hcount v))).trans
            (le_add_of_nonneg_right (herr v)))
      · have he : err v = Real.log p.val := by simp [err, hv, le_of_not_gt hp]
        exact hbound.trans (he ▸ le_add_of_nonneg_left (add_nonneg (hcount v) (hloc v)))
  have hlcount : Emb.light count := by
    refine (Emb.light_sum (s := S) (f := fun R ↦ detector R Q) ?_).of_nonneg_of_le hcount
      (fun _ ↦ min_le_right _ _)
    intro R _
    rw [← loc_point R Q]
    exact (loc_tropical _).light Q
  have hfin := localRad_fin (a := y) (fun i h ↦ h0 i (congrArg Subtype.val h))
  have hrad : Emb.mean qbar (fun v ↦ localRad y (w v)) = rad K (Q.res ∘ t) := by
    rw [Emb.mean_comp_place _ _ hfin, rad_eq (x := Q.res ∘ t) hKt, radical_eq_mean]
    rfl
  have hmean := Emb.mean_mono (Emb.light_comp_place K.val.toRingHom _ hfin)
    ((hlcount.add ((loc_tropical V).light Q)).add (light_small_primes B)) hlocal
  rw [Emb.mean_add, Emb.mean_add, hrad] at hmean
  exact hmean

end AbcDConjecture.Extended
