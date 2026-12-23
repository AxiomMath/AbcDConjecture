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
public import AbcDConjecture.Vojta.Unbounded.Four.Arithmetic
public import AbcDConjecture.Vojta.Unbounded.Four.CurveHeight.TropicalExpressions
public import AbcDConjecture.Transcendence.Arith.Adelic.Defs
public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
import AbcDConjecture.Vojta.Unbounded.Four.EvaluationField
import AbcDConjecture.Vojta.Unbounded.LocalRadical
import AbcDConjecture.Vojta.Unbounded.RadicalProperties
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification

/-!
# The radical's adelic charges

Over fields containing the required evaluations, a positive value of a tropical expression with
integral coefficients is at least one local charge.
-/

noncomputable section
namespace AbcDConjecture.Vojta.Unbounded.Four.CurveHeight

open AbcDConjecture.Transcendence (qbar)

open AbcDConjecture.Transcendence.Arith

variable (E : IntermediateField ℚ qbar) [NumberField E]

/-- One step of the valuation (zero at infinity). -/
public def gamma (v : Emb qbar) : ℝ :=
  Geometry.ArithmeticJacobian.step (v.comap E.val.toRingHom).place

variable {ι : Type*}

open Classical in
/-- The local radical vanishes when all coordinate absolute values agree. -/
@[expose] public def charge (x : ι → qbar) (v : Emb qbar) : ℝ :=
  if ∀ i j, v.abv (x i) = v.abv (x j) then 0 else gamma E v

public lemma gamma_nonneg (v : Emb qbar) : 0 ≤ gamma E v :=
  Geometry.ArithmeticJacobian.step_nonneg _

public lemma charge_nonneg (x : ι → qbar) (v : Emb qbar) : 0 ≤ charge E x v := by
  unfold charge
  split
  · exact le_rfl
  · exact gamma_nonneg ..

public lemma charge_le (x : ι → qbar) (v : Emb qbar) : charge E x v ≤ gamma E v := by
  unfold charge
  split
  · exact gamma_nonneg ..
  · exact le_rfl

public lemma gamma_le {v : Emb qbar} {p : Nat.Primes} (hp : v.base = some p) :
    gamma E v ≤ Real.log p.val := by
  have h : (v.comap E.val.toRingHom).place.base = some p := by simpa
  unfold gamma
  cases hv : (v.comap E.val.toRingHom).place with
  | inf => rw [hv] at h; cases h
  | fin w =>
    rw [hv] at h
    have : w.resPrime = p := Option.some.inj h
    subst p
    exact (le_add_of_nonneg_left (Geometry.ArithmeticJacobian.ram_nonneg _)).trans_eq
      (Geometry.ArithmeticJacobian.ram_add_step w)

public lemma mean_charge [Finite ι] {x : ι → qbar} (hx : ∀ i, x i ∈ E) (hx0 : ∀ i, x i ≠ 0) :
    Emb.light (charge E x) ∧ Emb.mean qbar (charge E x) = rad E x := by
  let y : ι → E := fun i => ⟨x i, hx i⟩
  have hc (v : Emb qbar) : localRad y (v.comap E.val.toRingHom).place = charge E x v := by
    have hy i : (v.comap E.val.toRingHom).place.abv (y i) = v.abv (x i) := by
      rw [Emb.place_abv, Emb.abv_comap]
      rfl
    unfold localRad charge
    classical
    refine if_congr (forall_congr' fun i => forall_congr' fun j => ?_) rfl rfl
    rw [hy, hy]
  have hy0 : ∀ i, y i ≠ 0 := fun i h => hx0 i (congrArg Subtype.val h)
  rw [← funext hc]
  refine ⟨Emb.light_comp_place _ _ (localRad_fin hy0), ?_⟩
  rw [Emb.mean_comp_place _ _ (localRad_fin hy0), rad_eq hx, radical_eq_mean]
  rfl

variable {F : Type*} [Field F] [Algebra qbar F]
    {d : Divisor qbar F} {L : Place qbar F → Emb qbar → ℝ}

private lemma values (h : Tropical d L) :
    ∃ s : Finset F, ∀ (P : Place qbar F) (E : IntermediateField ℚ qbar),
      (∀ z ∈ s, P.res z ∈ E) → ∀ v : Emb qbar,
      ∃ a : qbar, a ∈ E ∧ a ≠ 0 ∧ L P v = Real.log (v.abv a) := by
  classical
  induction h with
  | zero => exact ⟨∅, fun _ E _ _ => ⟨1, E.one_mem, one_ne_zero, by simp⟩⟩
  | @of_ne_zero x _ =>
    refine ⟨{x}, fun P E h v => ?_⟩
    by_cases hx : P.res x = 0
    · exact ⟨1, E.one_mem, one_ne_zero, by simp [ld, hx]⟩
    · exact ⟨P.res x, h x (by simp), hx, rfl⟩
  | sub _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun P E h v => ?_⟩
    obtain ⟨a, ha, ha0, ea⟩ := hs P E (fun z hz => h z (Finset.mem_union_left _ hz)) v
    obtain ⟨b, hb, hb0, eb⟩ := ht P E (fun z hz => h z (Finset.mem_union_right _ hz)) v
    exact ⟨a / b, E.div_mem ha hb, div_ne_zero ha0 hb0, by
      rw [Pi.sub_apply, Pi.sub_apply, ea, eb, map_div₀,
        Real.log_div (v.abv.pos ha0).ne' (v.abv.pos hb0).ne']⟩
  | @sup _ _ L M _ _ ih jh =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := jh
    refine ⟨s ∪ t, fun P E h v => ?_⟩
    rw [Pi.sup_apply, Pi.sup_apply]
    rcases le_total (L P v) (M P v) with hle | hle
    · rw [sup_eq_right.mpr hle]
      exact ht P E (fun z hz => h z (Finset.mem_union_right _ hz)) v
    · rw [sup_eq_left.mpr hle]
      exact hs P E (fun z hz => h z (Finset.mem_union_left _ hz)) v

/-- A positive tropical value is at least one local valuation step whenever the field
contains the evaluations in a fixed finite set. -/
public lemma Tropical.granularity (h : Tropical d L) :
    ∃ s : Finset F, ∀ (P : Place qbar F) (E : IntermediateField ℚ qbar) [NumberField E],
      (∀ z ∈ s, P.res z ∈ E) →
      ∀ v : Emb qbar, 0 < L P v → gamma E v ≤ L P v := by
  obtain ⟨s, hs⟩ := values h
  refine ⟨s, fun P E _ hf v hv => ?_⟩
  obtain ⟨a, ha, _, e⟩ := hs P E hf v
  have hv' : L P v = Real.log ((v.comap E.val.toRingHom).place.abv ⟨a, ha⟩) := by
    rw [e, Emb.place_abv, Emb.abv_comap]
    rfl
  unfold gamma
  cases hw : (v.comap E.val.toRingHom).place with
  | inf => exact hv.le
  | fin w =>
    rw [hw, AbcDConjecture.Transcendence.Arith.Place.abv_fin] at hv'
    rw [hv'] at hv ⊢
    rw [Geometry.ArithmeticJacobian.step_eq_log w]
    exact Real.log_le_log w.step_pos (le_of_not_gt fun lt =>
      hv.not_ge (Real.log_nonpos (w.abv.nonneg _) ((w.abv_lt_step_iff _).mp lt)))

end AbcDConjecture.Vojta.Unbounded.Four.CurveHeight
