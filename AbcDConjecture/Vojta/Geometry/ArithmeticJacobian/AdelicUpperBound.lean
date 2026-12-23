/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.FunctionField
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.OpenBound
public import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Vojta.Comparison.Reduction
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Ramification
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Statements
import Mathlib.Data.Finsupp.Order
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Sober

/-!
# The adelic estimate from a logarithmic Jacobian atlas

At moving places a chart chosen near the center incurs at most the boundary contact cost;
at fixed places the difference is bounded by an adelic error. The product formula removes
the reference frame, leaving the bounded-degree arithmetic Jacobian estimate.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry CategoryTheory Filter Topology
open AbcDConjecture.Transcendence.Arith

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge

private lemma move_or_fix {ι β : Type} (u : Ultrafilter ι) (g : ι → β) :
    Tendsto g u cofinite ∨ ∃ b, ∀ᶠ i in u, g i = b := by
  rcases (u.map g).le_cofinite_or_eq_pure with h | ⟨b, hb⟩
  · exact Or.inl h
  · refine Or.inr ⟨b, ?_⟩
    change {b} ∈ u.map g
    rw [hb]
    rfl

private def maxCharge : Option Nat.Primes → ℝ
  | none => 0
  | some p => Real.log p.val

private lemma step_le {E : Type} [Field E] [NumberField E] (v : Place E) :
    step v ≤ maxCharge v.base := by
  cases v with
  | inf _ => exact le_rfl
  | fin w =>
    refine div_le_self ?_ (by exact_mod_cast w.e_pos)
    exact Real.log_nonneg (by exact_mod_cast w.resPrime.prop.one_lt.le)

private lemma eventually_forall_choice {ι : Type} {u : Filter ι} {G : ι → Type}
    [∀ i, Nonempty (G i)] {p : ∀ i, G i → Prop} (h : ∀ g : ∀ i, G i, ∀ᶠ i in u, p i (g i)) :
    ∀ᶠ i in u, ∀ z, p i z := by
  classical
  have hsel (i : ι) : ∃ z, p i z → ∀ z', p i z' := by
    by_cases hi : ∀ z, p i z
    · exact ⟨Classical.ofNonempty, fun _ => hi⟩
    · obtain ⟨z, hz⟩ := not_forall.mp hi
      exact ⟨z, fun hp => (hz hp).elim⟩
  choose g hg using hsel
  exact (h g).mono fun i hi => hg i hi

section Local

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}

/-- The local term of `countingValue`, using the base-field structure induced by the point. -/
def localCountingValue (M : Vojta.CountingModel π) (D : Set X)
    {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E) (v : Place E) : ℝ :=
  letI := (Spec.preimage (y.hom ≫ π)).hom.toAlgebra
  M.localCount D ⟨y.hom, (Spec.map_preimage _).symm⟩ v

private lemma localCountingValue_nonneg (M : Vojta.CountingModel π) (D : Set X)
    {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E) (v : Place E) :
    0 ≤ localCountingValue M D y v := by
  let := (Spec.preimage (y.hom ≫ π)).hom.toAlgebra
  exact M.localCount_nonneg D ⟨y.hom, (Spec.map_preimage _).symm⟩ v

private lemma countingValue_eq_sum (M : Vojta.CountingModel π) (D : Set X)
    {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E) :
    countingValue M D y = ∑ᶠ v : Place E, v.weight * localCountingValue M D y v := by
  let := (Spec.preimage (y.hom ≫ π)).hom.toAlgebra
  exact M.count_eq_mean D (F := E) ⟨y.hom, (Spec.map_preimage _).symm⟩

private lemma finite_localCountingValue (M : Vojta.CountingModel π) {D : Set X}
    (hD : IsClosed D) {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E)
    (hy : y.support ∉ D) : Function.HasFiniteSupport (localCountingValue M D y) := by
  classical
  let := (Spec.preimage (y.hom ≫ π)).hom.toAlgebra
  let z : Vojta.Pt π E := ⟨y.hom, (Spec.map_preimage _).symm⟩
  refine ((Vojta.Comparison.finite_contact M z D hD hy).image Place.fin).subset ?_
  intro v hv
  change M.localCount D z v ≠ 0 at hv
  cases v with
  | inf _ => exact (hv rfl).elim
  | fin w =>
    refine ⟨w, ?_, rfl⟩
    by_contra hw
    exact hv (ite_eq_right hw)

variable [IsIntegral X] {D : Set X} {L : Scheme.Line X}
variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {x : ∀ i, Scheme.pt X (F i)} {u : Ultrafilter ι} {v : ∀ i, Place (F i)} {c : X}

private lemma unit_moving
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hc : IsCenter u x v c) (hv : Tendsto (fun i => (v i).base) u cofinite)
    {a : X.functionField} (ha : UnitAt c a) :
    ∀ᶠ i in u, (v i).abv (eval x a i) = 1 := by
  obtain ⟨s, hs, hs'⟩ := ha
  obtain ⟨A, hA⟩ := hc.upper hs
  obtain ⟨B, hB⟩ := (hc.unit_iff hs).mp (Pi.isUnit_iff.mp s.isUnit _)
  have ev (P : PlaceBound) : ∀ᶠ i in u, P (v i).base = 0 := hv.eventually P.hasFiniteSupport
  have hg := (hs.eventually.filter_mono (genericPoint_specializes _)).self_of_nhds
  filter_upwards [hA, hB, ev A, ev B, eval_eq hx hg hs'] with i hA hB ha hb he
  rw [ha, Real.exp_zero] at hA
  rw [hb, neg_zero, Real.exp_zero] at hB
  rw [he]
  exact hA.antisymm hB

private lemma penalty_le_localCount (M : Vojta.CountingModel π)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X))) (hc : IsCenter u x v c)
    (hmoving : Tendsto (fun i => (v i).base) u cofinite → c ∈ D →
      ∀ᶠ i in u, step (v i) ≤ localCountingValue M D (x i) (v i))
    {n : ℕ} (f : Fin n → X.functionField) (hf : c ∉ D → ∀ j, UnitAt c (f j)) :
    ∃ P : PlaceBound, ∀ᶠ i in u, penalty (v i) (fun j => eval x (f j) i) ≤
      localCountingValue M D (x i) (v i) + P (v i).base := by
  rcases move_or_fix u (fun i => (v i).base) with hv | ⟨b, hb⟩
  · refine ⟨0, ?_⟩
    simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero]
    by_cases h : c ∈ D
    · exact (hmoving hv h).mono fun i hi => (penalty_le ..).trans hi
    · filter_upwards [eventually_all.mpr (fun j => unit_moving hx hc hv (hf h j))] with i hi
      rw [penalty_of_unit hi]
      exact localCountingValue_nonneg M D (x i) (v i)
  · refine ⟨Finsupp.single b (maxCharge b), ?_⟩
    filter_upwards [hb] with i hi
    refine (penalty_le ..).trans ((step_le _).trans ?_)
    rw [hi, Finsupp.single_eq_same]
    exact le_add_of_nonneg_left (localCountingValue_nonneg M D (x i) (v i))

variable [CharZero X.functionField] (T : Atlas L D)

private def jacobian (a : T.A) : X.functionField := T.b.det (fun j => dlog ℚ (T.f a j))

private lemma det_frame
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (v : ∀ i, Place (F i)) (a : T.A) :
    ∀ᶠ i in u, Real.log ((v i).abv ((x i).eval (T.frame a))) =
      Real.log ((v i).abv ((x i).eval T.refFrame)) +
        Real.log ((v i).abv (eval x (jacobian T a) i)) := by
  filter_upwards [eval_eq hx (f := jacobian T a) (T.ratio a).1 (T.ratio a).2] with i he
  have hn (s : (Scheme.Raw X)ˣ) : (v i).abv ((x i).eval s) ≠ 0 :=
    ((v i).abv.pos ((s.isUnit.map _).ne_zero)).ne'
  rw [he, ← Real.log_mul (hn _) ?_, ← map_mul, ← map_mul, Units.mul_inv_cancel_left]
  exact hn (T.refFrame⁻¹ * T.frame a)

private lemma local_upper (M : Vojta.CountingModel π) (m : HeightMetric L)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hcenter : ∀ v : ∀ i, Place (F i), ∃ c, IsCenter u x v c)
    (hcontact : ∀ (v : ∀ i, Place (F i)) (c : X), IsCenter u x v c →
      Tendsto (fun i => (v i).base) u cofinite → c ∈ D →
      ∀ᶠ i in u, step (v i) ≤ localCountingValue M D (x i) (v i))
    {P : ι → PlaceBound} (hP : Tendsto P u atTop) :
    ∀ᶠ i in u, ∀ v : Place (F i), ∃ a : T.A,
      m.price (x i) v - Real.log (v.abv ((x i).eval T.refFrame)) -
        localCountingValue M D (x i) v - P i v.base ≤
      Real.log (v.abv (eval x (jacobian T a) i)) - penalty v (fun j => eval x (T.f a j) i) := by
  have (i : ι) : Nonempty (Place (F i)) := ⟨.inf Classical.ofNonempty⟩
  apply eventually_forall_choice
  intro v
  obtain ⟨c, hc⟩ := hcenter v
  obtain ⟨a, ha, hf⟩ := T.cover c
  obtain ⟨B, hB⟩ := m.frame hc ha (Pi.isUnit_iff.mp (T.frame a).isUnit _)
  obtain ⟨A, hA⟩ := penalty_le_localCount M hx hc (hcontact v c hc) _ hf
  filter_upwards [hB, det_frame T hx v a, hA, hP.eventually (eventually_ge_atTop (B + A))]
    with i hb he ha hp
  have hp' := hp (v i).base
  rw [Finsupp.add_apply] at hp'
  exact ⟨a, by linarith only [(abs_le.mp hb).2, he, ha, hp']⟩

end Local

open Function

private lemma local_sum {E : Type} [Field E] [NumberField E] (P : PlaceBound)
    {p c j : Place E → ℝ} (hp : HasFiniteSupport p) (hc : HasFiniteSupport c)
    (hj : ∀ᶠ v in cofinite, j v ≤ 0) (r : E)
    (h : ∀ v : Place E, p v - Real.log (v.abv r) - c v - P v.base ≤ j v) :
    (∑ᶠ v, Place.weight v * p v) ≤
     (∑ᶠ v, Place.weight v * j v) + (∑ᶠ v, Place.weight v * c v) + (∑ᶠ b, P b) := by
  let r' (v : Place E) := Real.log (v.abv r)
  have hr : HasFiniteSupport r' := Place.hasFiniteSupport_log r
  have hP := Place.hasFiniteSupport_base (K := E) P.hasFiniteSupport
  have hj : HasFiniteSupport j := by
    have h0 : ∀ᶠ v in cofinite, p v - r' v - c v - P v.base = 0 :=
      ((hp.sub hr).sub hc).sub hP
    exact eventually_cofinite.mp ((hj.and h0).mono fun v hv => hv.1.antisymm (hv.2 ▸ h v))
  rw [← Place.weighted_base E P.hasFiniteSupport, add_right_comm, ← sub_le_iff_le_add,
    ← sub_le_iff_le_add]
  have sums {g : Place E → ℝ} (hg : HasFiniteSupport g) :=
    hasSum_finsum (hg.mul_right Place.weight)
  have hd : HasSum (fun v => Place.weight v * p v - v.weight * r' v)
      (∑ᶠ v : Place E, v.weight * p v) := by
    simpa only [r', Pi.mul_apply, Place.product_formula, sub_zero] using (sums hp).sub (sums hr)
  refine hasSum_le (fun v => ?_) ((hd.sub (sums hc)).sub (sums hP)) (sums hj)
  simpa only [Pi.mul_apply, mul_sub, r'] using mul_le_mul_of_nonneg_left (h v) v.weight_pos.le

/-- A proper closed subset of an integral scheme does not contain the generic point. -/
lemma generic_avoid {X : Scheme.{0}} [IsIntegral X] {Z : Set X}
    (hc : IsClosed Z) (hn : Z ≠ Set.univ) : genericPoint X ∉ Z :=
  fun h => hn (Set.eq_univ_of_univ_subset (((genericPoint_spec X).mem_closed_set_iff hc).mp h))

section Upper

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
  [IsIntegral X] [CharZero X.functionField] [Algebra.EssFiniteType ℚ X.functionField]
  {D : Set X} {L : Scheme.Line X} {ι : Type} {F : ι → Type}
  [∀ i, Field (F i)] [∀ i, NumberField (F i)] {x : ∀ i, Scheme.pt X (F i)} {u : Ultrafilter ι}

/-- A logarithmic Jacobian atlas gives an asymptotic height bound along a generic ultrafilter.
The local hypotheses are center selection and domination of the moving-place boundary charge at a
center on `D`. The boundary is closed and avoids the generic point. -/
theorem upper (jt : BoundedDegreeJacobianBound) (M : Vojta.CountingModel π)
    (hD : IsClosed D) (hg : genericPoint X ∉ D) (m : HeightMetric L) (T : Atlas L D)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hcenter : ∀ v : ∀ i, Place (F i), ∃ c, IsCenter u x v c)
    (hcontact : ∀ (v : ∀ i, Place (F i)) (c : X), IsCenter u x v c →
      Tendsto (fun i => (v i).base) u cofinite → c ∈ D →
      ∀ᶠ i in u, step (v i) ≤ localCountingValue M D (x i) (v i))
    (hd : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {H : ι → ℝ} (hH : Tendsto H u atTop)
    (hh : ∀ a : X.functionField, ∃ C : ℝ,
      ∀ᶠ i in u, NumberField.absLogHeight₁ (eval x a i) ≤ C * H i)
    {P : ι → PlaceBound} (hP : Tendsto P u atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in u, m.height (x i) ≤
      Vojta.normalizedLogDiscriminant (F i) + δ * H i + countingValue M D (x i) + ∑ᶠ b, P i b := by
  have ev : IsEval u (eval x) := ⟨eval_zero hx, eval_one hx, eval_add hx, eval_mul hx⟩
  have avoidD := hx.eventually (hD.isOpen_compl.mem_nhds hg)
  filter_upwards [avoidD, local_upper T M m hx hcenter hcontact hP,
    jt ev hd hH hh T.b T.f T.nonzero (jacobian T) (fun _ => rfl) T.det_ne_zero hδ]
    with i hi loc jac
  choose sel hsel using loc
  rw [countingValue_eq_sum, Vojta.normalizedLogDiscriminant_eq_log_abs_discr_div_finrank]
  refine le_trans ?_ (add_le_add_left (add_le_add_left (jac sel) _) _)
  refine local_sum _ (m.finite_price (x i)) (finite_localCountingValue M hD (x i) hi) ?_ _ hsel
  have h0 : ∀ᶠ v : Place (F i) in cofinite,
      Real.log (v.abv (eval x (jacobian T (sel v)) i)) = 0 :=
    finiteSupport_log (fun a => eval x (jacobian T a) i) sel
  filter_upwards [h0] with v hv
  exact sub_nonpos.mpr (hv.trans_le (penalty_nonneg ..))

private lemma asymptotic_bound (jt : BoundedDegreeJacobianBound) (M : Vojta.CountingModel π)
    (hD : IsClosed D) (hg : genericPoint X ∉ D) (m : HeightMetric L) (T : Atlas L D)
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hcenter : ∀ v : ∀ i, Place (F i), ∃ c, IsCenter u x v c)
    (hcontact : ∀ (v : ∀ i, Place (F i)) (c : X), IsCenter u x v c →
      Tendsto (fun i => (v i).base) u cofinite → c ∈ D →
      ∀ᶠ i in u, step (v i) ≤ localCountingValue M D (x i) (v i))
    {hA : X → ℝ}
    (hlo : ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ B : ℝ,
      ∀ {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E), y.support ∉ Z → B ≤ hA y.support)
    (hfun : ∀ s : Scheme.Raw X, Scheme.RegAt X (genericPoint X) s →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ), 0 < n ∧ ∃ B : ℝ,
        ∀ {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E), y.support ∉ Z →
          NumberField.absLogHeight₁ (y.eval s) ≤ n * hA y.support + B)
    (hd : ∃ r, ∀ i, Module.finrank ℚ (F i) ≤ r)
    {P : ι → PlaceBound} (hP : Tendsto P u atTop) {t : ι → ℝ} (ht : Tendsto t u atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, m.height (x i) ≤ Vojta.normalizedLogDiscriminant (F i) +
      ε * (hA (x i).support + t i) + countingValue M D (x i) + ∑ᶠ b, P i b := by
  have avoid (Z : Set X) (hc : IsClosed Z) (hn : genericPoint X ∉ Z) :
      ∀ᶠ i in u, (x i).support ∉ Z := hx.eventually (hc.isOpen_compl.mem_nhds hn)
  have hH : Tendsto (fun i => hA (x i).support + t i) u atTop := by
    obtain ⟨Z, hc, hn, B, lo⟩ := hlo
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ B ht)
    exact (avoid Z hc (generic_avoid hc hn)).mono fun i hi => add_le_add_left (lo (x i) hi) _
  refine upper jt M hD hg m T hx hcenter hcontact hd hH ?_ hP hε
  intro a
  obtain ⟨Z, hc, hn, n, hpos, B, est⟩ := hfun (genRepr a) (genRepr_reg a)
  refine ⟨n, ?_⟩
  filter_upwards [avoid Z hc (generic_avoid hc hn),
    ht.eventually (eventually_ge_atTop (B / n))] with i hi hit
  rw [mul_add]
  exact (est _ hi).trans (add_le_add_right ((div_le_iff₀' (by positivity)).mp hit) _)

end Upper

open TopologicalSpace

section Open

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
  [IsIntegral X] [CharZero X.functionField] [Algebra.EssFiniteType ℚ X.functionField]
  {D : Set X} {L : Scheme.Line X}

/-- The adelic atlas estimate gives a bound on a generic open set at any absolute degree cutoff.
The two height hypotheses bound the comparison height from below and dominate the absolute heights
of rational functions away from proper closed sets. -/
theorem bound_of_atlas (jt : BoundedDegreeJacobianBound) (M : Vojta.CountingModel π)
    (hD : IsClosed D) (hg : genericPoint X ∉ D) (T : Atlas L D)
    (hcenter : ∀ {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
      [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      (x : ∀ i, Scheme.pt X (F i)) (v : ∀ i, Place (F i)), ∃ c, IsCenter u x v c)
    (hcontact : ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
      [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      {x : ∀ i, Scheme.pt X (F i)} {v : ∀ i, Place (F i)} {c : X}, IsCenter u x v c →
        Tendsto (fun i => (v i).base) u cofinite → c ∈ D →
        ∀ᶠ i in u, step (v i) ≤ localCountingValue M D (x i) (v i))
    {hL hA : X → ℝ} (wL : IsWeil L hL)
    (hlo : ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ B : ℝ,
      ∀ {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E), y.support ∉ Z → B ≤ hA y.support)
    (hfun : ∀ s : Scheme.Raw X, Scheme.RegAt X (genericPoint X) s →
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ), 0 < n ∧ ∃ B : ℝ,
        ∀ {E : Type} [Field E] [NumberField E] (y : Scheme.pt X E), y.support ∉ Z →
          NumberField.absLogHeight₁ (y.eval s) ≤ n * hA y.support + B)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hL hA r ε := by
  unfold Bound
  by_contra! bad
  obtain ⟨m, C, hm⟩ := wL
  let J := @OpenNhds X.toTopCat (genericPoint X) × PlaceBound × ℝ
  let U (i : J) : X.Opens := i.1.1 ⊓ ⟨Dᶜ, hD.isOpen_compl⟩
  let P (i : J) := i.2.1
  let t (i : J) := i.2.2
  have hgen (i : J) : genericPoint X ∈ U i := ⟨i.1.2, hg⟩
  have hU (i : J) : (U i : Set X) ⊆ Dᶜ := fun _ hz => hz.2
  choose E field nf y mem deg gap using fun i =>
    bad (U i) (hgen i) (hU i) (ε * t i + (∑ᶠ b, P i b) + C)
  let prodF : Filter J := atBot ×ˢ (atTop ×ˢ atTop)
  let p := Ultrafilter.of prodF
  have tend : Tendsto (fun i : J => i) p prodF := tendsto_id'.mpr (Ultrafilter.of_le prodF)
  have gen : Tendsto (fun i => (y i).support) p (𝓝 (genericPoint X)) := by
    intro Z hz
    change ∀ᶠ i in p, (y i).support ∈ Z
    obtain ⟨W, hw, ho, hwg⟩ := mem_nhds_iff.mp hz
    filter_upwards [tend.fst.eventually (eventually_le_atBot ⟨⟨W, ho⟩, hwg⟩)] with i hi
    exact hw (hi (mem i).1)
  obtain ⟨i, hi⟩ := (asymptotic_bound jt M hD hg m T gen (hcenter p y)
    (fun _ _ hc => hcontact hc) hlo hfun ⟨r, deg⟩
    tend.snd.fst tend.snd.snd hε).exists
  linarith only [gap i, hi, (abs_le.mp (hm (y i))).2]

end Open

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge
