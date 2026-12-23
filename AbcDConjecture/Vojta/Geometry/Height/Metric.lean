/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
public import AbcDConjecture.Vojta.Geometry.Height.WeilProperties
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import AbcDConjecture.Transcendence.Arith.Place.Product
import AbcDConjecture.Transcendence.Arith.Place.Value
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import Mathlib.Data.Finsupp.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Functoriality of the absolute Weil height

A local generator can be changed at the cost of an adelic error. This gives metrics for
pullbacks, tensor products and inverses, with exact formulas for their sums. In particular,
a Weil height pulls back under any scheme morphism and can be changed by a bounded function.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open AbcDConjecture.Transcendence.Arith
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

namespace AbcDConjecture.Vojta.Geometry

theorem IsCenter.map {X Y : Scheme.{0}} {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)} {c : X} (h : IsCenter u x v c) (f : X ⟶ Y) :
    IsCenter u (fun i => Hom.pt f (x i)) v (f c) where
  support := (f.continuous.tendsto _).comp h.support
  upper hs := by simpa only [pt.eval_pt] using h.upper (hs.map f c)
  unit_iff hs := by
    simpa only [Hom.rawMap_apply, pt.eval_pt, isUnit_map_iff]
      using h.unit_iff (hs.map f c)

variable {X Y : Scheme.{0}} {L M : Line X}

section Local

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
variable {u : Ultrafilter ι} {v : ∀ i, Place (F i)} {x : ∀ i, pt X (F i)} {c : X}

namespace IsCenter

lemma eventually_ne (h : IsCenter u x v c) {s : Raw X}
    (hs : L.RegAt c s) (hn : IsUnit (s c)) :
    ∀ᶠ i in u, (x i).eval s ≠ 0 :=
  (h.support.eventually (hs.eventually_isUnit hn)).mono
    fun i hi => (hi.map (x i).evalOs).ne_zero

/-- Upper bound for a section relative to a local frame. -/
lemma section_upper (h : IsCenter u x v c) {s t : Raw X} (hs : L.RegAt c s)
    (ht : L.RegAt c t) (hn : IsUnit (t c)) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (x i).eval s ≠ 0 →
      Real.log ((v i).abv ((x i).eval s)) - Real.log ((v i).abv ((x i).eval t))
        ≤ C (v i).base := by
  obtain ⟨r, hr, he⟩ := ht.exists_inv hn
  change Raw X at r
  have hrs : (1 : Line X).RegAt c (s * r) := by simpa only [mul_inv_cancel] using hs.mul hr
  obtain ⟨C, hc⟩ := h.upper hrs.scheme
  refine ⟨C, ?_⟩
  filter_upwards [hc, h.support.eventually he, h.eventually_ne ht hn] with i hi he ht hs
  have e : (x i).eval t * (x i).eval r = 1 := by
    rw [← map_mul, ← map_one (x i).eval]
    exact (x i).eval_congr he
  have er := eq_inv_of_mul_eq_one_right e
  rw [map_mul, er, ← div_eq_mul_inv, map_div₀] at hi
  have hs := (v i).abv.pos hs
  have ht := (v i).abv.pos ht
  rw [← Real.log_div hs.ne' ht.ne', Real.log_le_iff_le_exp (div_pos hs ht)]
  exact hi

lemma change_frame (h : IsCenter u x v c) {s t : Raw X}
    (hs : L.RegAt c s) (hs' : IsUnit (s c)) (ht : L.RegAt c t) (ht' : IsUnit (t c)) :
    AdNear u v (fun i => Real.log ((v i).abv ((x i).eval s)))
      (fun i => Real.log ((v i).abv ((x i).eval t))) := by
  obtain ⟨C, hc⟩ := h.section_upper hs ht ht'
  obtain ⟨D, hd⟩ := h.section_upper ht hs hs'
  refine ⟨C ⊔ D, ?_⟩
  filter_upwards [hc, hd, h.eventually_ne hs hs', h.eventually_ne ht ht'] with i hi hj is it
  exact abs_le.mpr ⟨neg_le.mp (by rw [neg_sub]; exact le_max_of_le_right (hj it)),
    le_max_of_le_left (hi is)⟩

end IsCenter

namespace HeightMetric

lemma upper (m : HeightMetric L) (h : IsCenter u x v c)
    {s : Raw X} (hs : L.RegAt c s) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (x i).eval s ≠ 0 →
      Real.log ((v i).abv ((x i).eval s)) - m.price (x i) (v i) ≤ C (v i).base := by
  obtain ⟨t, ht⟩ := L.exists_frame' c
  have ht' := Pi.isUnit_iff.mp t.isUnit c
  obtain ⟨C, hc⟩ := h.section_upper hs ht ht'
  obtain ⟨D, hd⟩ := (m.frame h ht ht').symm
  refine ⟨C + D, ?_⟩
  filter_upwards [hc, hd] with i hi hj hx
  simpa only [Finsupp.add_apply, sub_add_sub_cancel] using
    add_le_add (hi hx) (abs_le.mp hj).2

end HeightMetric

end Local

namespace HeightMetric

/-- To construct a metric it suffices to check closeness to a single local
frame at each center. -/
def ofFrame (p : ∀ {F : Type} [Field F] [NumberField F], pt X F → Place F → ℝ)
    (h : ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
      [∀ i, NumberField (F i)] {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)}
      {c : X}, IsCenter u x v c →
        ∃ s : Raw X, L.RegAt c s ∧ IsUnit (s c) ∧
          AdNear u v (fun i => p (x i) (v i))
            (fun i => Real.log ((v i).abv ((x i).eval s)))) :
    HeightMetric L where
  price := p
  frame hc _ ht ht' := by
    obtain ⟨s, hs, hs', he⟩ := h hc
    exact he.trans (hc.change_frame hs hs' ht ht')

def principal (s : (Raw X)ˣ) : HeightMetric (principalLine X s) :=
  ofFrame (fun x v => Real.log (v.abv (x.eval s)))
    (fun _ => ⟨_, reg_principalLine X s _, Pi.isUnit_iff.mp s.isUnit _, AdNear.refl _⟩)

def pull (m : HeightMetric L) (f : Y ⟶ X) : HeightMetric (lineMap f L) :=
  ofFrame (fun y v => m.price (Hom.pt f y) v) (by
    intro ι u F _ _ y v c h
    obtain ⟨s, hs⟩ := L.exists_frame' (f c)
    refine ⟨_, hs.pull f c, Pi.isUnit_iff.mp (s.isUnit.map (Hom.rawMap f)) c, ?_⟩
    simpa only [pt.eval_pt] using
      m.frame (h.map f) hs (Pi.isUnit_iff.mp s.isUnit _))

def mul (l : HeightMetric L) (m : HeightMetric M) : HeightMetric (L * M) :=
  ofFrame (fun x v => l.price x v + m.price x v) (by
    intro ι u F _ _ x v c h
    obtain ⟨s, hs⟩ := L.exists_frame' c
    obtain ⟨t, ht⟩ := M.exists_frame' c
    have hs' := Pi.isUnit_iff.mp s.isUnit c
    have ht' := Pi.isUnit_iff.mp t.isUnit c
    refine ⟨_, hs.mul ht, hs'.mul ht', ((l.frame h hs hs').add (m.frame h ht ht')).trans ?_⟩
    refine AdNear.of_eventuallyEq (Eventually.of_forall fun i => ?_)
    have ne (r : (Raw X)ˣ) : (v i).abv ((x i).eval r) ≠ 0 :=
      ((r.isUnit.map (x i).eval).map (v i).abv).ne_zero
    dsimp only
    rw [map_mul, map_mul, Real.log_mul (ne s) (ne t)])

def inv (m : HeightMetric L) : HeightMetric L⁻¹ :=
  ofFrame (fun x v => -m.price x v) (by
    intro ι u F _ _ x v c h
    obtain ⟨s, hs⟩ := L.exists_frame' c
    refine ⟨_, hs.inv, Pi.isUnit_iff.mp (s⁻¹).isUnit c,
      (m.frame h hs (Pi.isUnit_iff.mp s.isUnit c)).neg.trans ?_⟩
    refine AdNear.of_eventuallyEq (Eventually.of_forall fun i => ?_)
    have e : (x i).eval ↑(s⁻¹) = ((x i).eval s)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    dsimp only
    rw [e, map_inv₀, Real.log_inv])

variable {F : Type} [Field F] [NumberField F]

private lemma center_const (x : pt X F) (u : Ultrafilter (Place F))
    (hu : (u : Filter (Place F)) ≤ cofinite) :
    IsCenter u (fun _ => x) (fun v => v) x.support where
  support := tendsto_const_nhds
  upper {s} _ := ⟨0, ((Place.eventually_le_one (x.eval s)).filter_mono hu).mono
    fun _ hi => by simpa using hi⟩
  unit_iff {s} _ := by
    rw [← isUnit_map_iff x.evalOs, ← pt.eval_def, isUnit_iff_ne_zero]
    constructor
    · intro h
      exact ⟨0, ((Place.eventually_one h).filter_mono hu).mono fun _ hi => by simp [hi]⟩
    · rintro ⟨C, hc⟩
      obtain ⟨v, hv⟩ := hc.exists
      exact v.abv.pos_iff.mp ((Real.exp_pos _).trans_le hv)

lemma finite_price (m : HeightMetric L) (x : pt X F) :
    Function.HasFiniteSupport (m.price x) := by
  change ∀ᶠ v in cofinite, m.price x v = 0
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  change ∀ᶠ v in u, m.price x v = 0
  obtain ⟨s, hs⟩ := L.exists_frame' x.support
  obtain ⟨C, hC⟩ := m.frame (center_const x u hu) hs (Pi.isUnit_iff.mp s.isUnit _)
  have ev : ∀ᶠ v : Place F in u, C v.base = 0 :=
    hu (Place.hasFiniteSupport_base C.hasFiniteSupport)
  filter_upwards [hC, ev, (Place.eventually_log (x.eval s)).filter_mono hu] with v hv h1 h2
  simpa [h1, h2] using hv

lemma finite_weighted (m : HeightMetric L) (x : pt X F) :
    Function.HasFiniteSupport fun v : Place F => v.weight * m.price x v :=
  (m.finite_price x).mul_right Place.weight

lemma height_principal (s : (Raw X)ˣ) (x : pt X F) :
    (principal s).height x = 0 :=
  Place.product_formula (x.eval s)

lemma height_mul (l : HeightMetric L) (m : HeightMetric M) (x : pt X F) :
    (l.mul m).height x = l.height x + m.height x := by
  simpa only [← mul_add] using!
    finsum_add_distrib (l.finite_weighted x) (m.finite_weighted x)

lemma height_inv (m : HeightMetric L) (x : pt X F) :
    m.inv.height x = -m.height x := by
  simp only [height, inv, ofFrame, mul_neg, finsum_neg_distrib]

end HeightMetric

namespace IsWeil

variable {h k : X → ℝ}

lemma principal (s : (Raw X)ˣ) : IsWeil (principalLine X s) (fun _ => 0) :=
  ⟨HeightMetric.principal s, 0, fun _ => by simp [HeightMetric.height_principal]⟩

lemma one : IsWeil (1 : Line X) (fun _ => 0) := by
  simpa only [map_one] using principal (1 : (Raw X)ˣ)

lemma pull (hh : IsWeil L h) (f : Y ⟶ X) :
    IsWeil (lineMap f L) (fun y => h (f y)) :=
  let ⟨m, C, hm⟩ := hh
  ⟨m.pull f, C, fun y => hm (Hom.pt f y)⟩

lemma mul (hh : IsWeil L h) (hk : IsWeil M k) :
    IsWeil (L * M) (fun x => h x + k x) := by
  obtain ⟨l, C, hl⟩ := hh
  obtain ⟨m, D, hm⟩ := hk
  refine ⟨l.mul m, C + D, fun x => ?_⟩
  rw [HeightMetric.height_mul, add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (hl x) (hm x))

lemma iso (hh : IsWeil L h) (e : L.Isomorphic M) : IsWeil M h := by
  obtain ⟨s, rfl⟩ := e
  simpa only [zero_add] using (principal s).mul hh

lemma inv (hh : IsWeil L h) : IsWeil L⁻¹ (fun x => -h x) := by
  obtain ⟨m, C, hm⟩ := hh
  refine ⟨m.inv, C, fun x => ?_⟩
  rw [HeightMetric.height_inv, neg_sub_neg, abs_sub_comm]
  exact hm x

lemma div (hh : IsWeil L h) (hk : IsWeil M k) :
    IsWeil (L / M) (fun x => h x - k x) := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hh.mul hk.inv

lemma pow (hh : IsWeil L h) (n : ℕ) : IsWeil (L ^ n) (fun x => n * h x) := by
  induction n with
  | zero => simpa using (one (X := X))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hh

end IsWeil

variable (S : CenterSpec) {K : Type} [Field K] [NumberField K]

/-- A monotone adelic bound that exists along every centered ultrafilter can be chosen
uniformly over all number-field points and places. -/
lemma CenterSpec.uniform (S : CenterSpec) (π : X ⟶ Sp K) [IsProper π]
    (P : ∀ {F : Type} [Field F] [NumberField F], pt X F → Place F → ℝ → Prop)
    (mono : ∀ {F : Type} [Field F] [NumberField F] (x : pt X F) (v : Place F),
      Monotone (P x v))
    (test : ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
      [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      {x : ∀ i, pt X (F i)} {v : ∀ i, Place (F i)} {c : X}, IsCenter u x v c →
        ∃ C : PlaceBound, ∀ᶠ i in u, P (x i) (v i) (C (v i).base)) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F) (v : Place F),
      P x v (C v.base) := by
  by_contra! h
  choose F fld nf x v h using h
  let u := Ultrafilter.of (atTop (α := PlaceBound))
  obtain ⟨c, hc⟩ := S.exists_center π u x v
  obtain ⟨C, hC⟩ := test hc
  have ev : ∀ᶠ D in u, C ≤ D := Ultrafilter.of_le _ (eventually_ge_atTop C)
  obtain ⟨D, he, hle⟩ := (hC.and ev).exists
  exact h D (mono _ _ (hle _) he)

include S in
/-- The local upper bound for a global section holds uniformly at all points and places. -/
lemma HeightMetric.uniform_upper (m : HeightMetric L) (π : X ⟶ Sp K) [IsProper π]
    {s : Raw X} (hs : L.Reg s) :
    ∃ C : PlaceBound, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F) (v : Place F),
      x.eval s ≠ 0 → Real.log (v.abv (x.eval s)) - m.price x v ≤ C v.base :=
  S.uniform π (fun x v C => x.eval s ≠ 0 →
    Real.log (v.abv (x.eval s)) - m.price x v ≤ C)
    (fun _ _ _ _ hle h hn => (h hn).trans hle)
    (fun h => m.upper h (hs _))

namespace IsWeil

include S

/-- A Weil height is bounded below where a global section is a unit in the chosen frame. -/
lemma lower {h : X → ℝ} (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {s : Raw X} (hs : L.Reg s) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
      IsUnit (s x.support) → C ≤ h x.support := by
  obtain ⟨m, C, hm⟩ := hh
  obtain ⟨D, hD⟩ := m.uniform_upper S π hs
  refine ⟨-C - ∑ᶠ b, D b, fun x hx => ?_⟩
  have hn : x.eval s ≠ 0 := (hx.map x.evalOs).ne_zero
  have e := D.weighted_sub_le (Place.hasFiniteSupport_log (x.eval s)) (m.finite_price x)
    (fun v => hD x v hn)
  rw [Place.product_formula, ← HeightMetric.height] at e
  linarith only [e, (abs_le.mp (hm x)).1]

/-- A Weil height for a big line bundle is bounded below off a proper closed subset. -/
lemma lower_big {h : X → ℝ} (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π] (hL : Big L) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : pt X F), x.support ∉ Z → C ≤ h x.support := by
  obtain ⟨n, hn, s, hs, ⟨x, hx⟩, _⟩ := hL
  obtain ⟨C, hC⟩ := (hh.pow n).lower S π hs
  refine ⟨_, (unitOpen X s).isOpen.isClosed_compl, ?_, C / n, fun y hy => ?_⟩
  · intro he
    exact he.ge (Set.mem_univ x) (hs.mem_unitOpen.mpr hx)
  · exact (div_le_iff₀' (by positivity)).mpr (hC y (hs.mem_unitOpen.mp (not_not.mp hy)))

/-- Two Weil heights for the same line bundle differ by a uniformly bounded quantity. -/
lemma unique {h k : X → ℝ} (hh : IsWeil L h) (hk : IsWeil L k) (π : X ⟶ Sp K) [IsProper π] :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : pt X F),
      |h x.support - k x.support| ≤ C := by
  have d := hh.div hk
  have e := hk.div hh
  rw [div_self'] at d e
  obtain ⟨C, hC⟩ := d.lower S π (Transcendence.LineBundle.reg_one _)
  obtain ⟨D, hD⟩ := e.lower S π (Transcendence.LineBundle.reg_one _)
  refine ⟨max (-C) (-D), fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · exact (neg_le.mp (le_max_left ..)).trans (hC x isUnit_one)
  · refine le_max_of_le_right (le_neg.mp ?_)
    simpa only [neg_sub] using hD x isUnit_one

end IsWeil

end AbcDConjecture.Vojta.Geometry
