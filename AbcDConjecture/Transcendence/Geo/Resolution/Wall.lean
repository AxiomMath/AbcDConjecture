/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.Border
public import AbcDConjecture.Transcendence.Geo.Resolution.Coefficient
public import AbcDConjecture.Transcendence.Geo.Resolution.Contact
public import AbcDConjecture.Transcendence.Geo.Resolution.Move
public import AbcDConjecture.Transcendence.Geo.Resolution.Place
public import AbcDConjecture.Transcendence.Geo.Resolution.Problem
public import Mathlib.Data.PNat.Basic
import AbcDConjecture.Transcendence.Geo.Resolution.Derivative
import AbcDConjecture.Transcendence.Geo.Resolution.Filtration
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Defs.Lattice
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Span

/-!
# Clearing a wall

To extend a contact across an old border label, cut by the wall by adding its marked
power and then descend the cut problem via coefficient expansion.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

local notation "van " a:arg => Ideal.span ({a} : Set _)

variable {k : Type} [Field k] [CharZero k]
variable {P Q : Place k} {B : Border P} {B' : Border Q}
  {m : ℕ+} {c : ℕ} {gentle : Prop} {F S : Finset ℕ} {i : ℕ}
  {C : Ideal P.A} {p : Problem P m} {s : Move P Q}

namespace Problem

/-- Add the marked power of the wall to the ideal of the problem. -/
def cut (p : Problem P m) (B : Border P) (i : ℕ) : Problem P m where
  H := p.H
  I := p.I ⊔ (B.wall i) ^ (m : ℕ)
  le := p.le.trans le_sup_left

lemma accept_cut (hc : Neat C) :
    (p.cut B i).Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  constructor
  · intro a
    refine ⟨⟨a.le, le_sup_left.trans a.order⟩, ?_⟩
    by_cases e : C = ⊤
    · rw [e]; exact le_top
    exact fun _ hx => (hc.isPrime e).mem_of_pow_mem m
      (a.sub (Submodule.mem_sup_right (Ideal.pow_mem_pow hx m)))
  · rintro ⟨a, h⟩
    exact ⟨a.le, sup_le a.order ((Ideal.pow_right_mono h _).trans pow_le_fil)⟩

lemma turn_cut (h : Neat p.H) (x : Cross B B' s S)
    (a : (p.cut B i).Accept s.C) :
    (p.cut B i).turn s = (p.turn s).cut B' i := by
  obtain ⟨ha, hi⟩ := (accept_cut s.neat).mp a
  have carries : s.Carries p.H m (p.cut B i).I ((p.turn s).cut B' i).I := by
    apply (s.carries_ctrl ha.order).sup
    rw [x.strict_of_le hi]
    simpa only [mul_one] using (s.carries_strict (H := p.H) hi).pow m
  exact Problem.ext rfl ((carries.ctrl_eq h a.le).trans
    (sup_eq_right.mpr ((p.turn s).cut B' i).le))

lemma similar_cut {p' : Problem P m}
    (h : Neat p.H) (h' : Neat p'.H) (sim : Similar B p p') :
    Similar B (p.cut B i) (p'.cut B i) := by
  refine Similar.coinduct (fun B q q' => ∃ p p', q = cut p B i ∧ q' = cut p' B i ∧
    Neat p.H ∧ Neat p'.H ∧ Similar B p p') ⟨_, _, rfl, rfl, h, h', sim⟩ ?_
  constructor
  · rintro _ _ _ _ ⟨p, p', rfl, rfl, _, _, s⟩ _ _ hc
    rw [accept_cut hc.neat, accept_cut hc.neat, s.accept hc]
  · rintro _ _ _ _ ⟨p, p', rfl, rfl, h, h', sim⟩ _ _ s _ x a
    obtain ⟨ha, hi⟩ := (accept_cut s.neat).mp a
    have b := (sim.accept x.center).mp ha
    exact ⟨_, _, turn_cut h x a, turn_cut h' x ((accept_cut s.neat).mpr ⟨b, hi⟩),
      neat_turn h ha, neat_turn h' b, sim.turn x ha⟩

/-- The coefficient problem obtained after cutting by the wall. -/
def wallCoeff (p : Problem P m) (B : Border P) (i : ℕ) : Problem P (big m) :=
  (p.cut B i).coeff (B.wall i)

/-- A certificate for a coefficient problem on a specified wall. -/
structure Wall (p : Problem P m) (B : Border P) (i : ℕ)
    (q : Problem P (big m)) : Prop where
  space : q.H = p.H ⊔ B.wall i
  expands : (p.cut B i).Expands q

lemma wall_coeff (h : Fits B F p.H c) (hi : i ∉ F) :
    p.Wall B i (p.wallCoeff B i) := by
  refine ⟨rfl, ?_⟩
  obtain ⟨t, e⟩ := (B.clean_wall i).exists_generator
  have hc : Clean ((p.cut B i).H ⊔ van t) (c + 1) := by
    rw [e]; exact h.meets.clean_wall hi
  rw [wallCoeff, ← e]
  apply expands_coeff (p := p.cut B i) h.clean _ hc
  apply h.clean.mem_jets_of_pow hc (p.cut B i).le
  apply Submodule.mem_sup_right
  exact Ideal.pow_mem_pow ((Ideal.span_singleton_le_iff_mem _).mp e.le) m

namespace Wall

variable {q : Problem P (big m)} (h : p.Wall B i q)
include h

lemma neat : Neat p.H := h.expands.some.neat

lemma similar {p' : Problem P m} {q' : Problem P (big m)}
    (h' : p'.Wall B i q') (sim : Similar B p p') :
    Similar B q q' :=
  (h.expands.similar.symm.trans (similar_cut h.neat h'.neat sim)).trans h'.expands.similar

lemma accept (hc : Neat C) :
    q.Accept C ↔ p.Accept C ∧ B.wall i ≤ C := by
  rw [← h.expands.accept hc, accept_cut hc]

lemma hit : q.Hit ↔ p.Hit ∧ i ∈ B.active := by
  rw [Hit, h.accept P.neat_m, le_m_iff, B.mem_active]

lemma turn (x : Cross B B' s S) (a : q.Accept s.C) :
    (p.turn s).Wall B' i (q.turn s) := by
  constructor
  · obtain ⟨b, hi⟩ := (h.accept s.neat).mp a
    change s.strict q.H = s.strict p.H ⊔ _
    rw [h.space, s.strict_sup b.le hi, x.strict_of_le hi]
  · have b := (h.expands.accept s.neat).mpr a
    rw [← turn_cut h.neat x b]
    exact h.expands.turn b

lemma deep_iff (hi : i ∈ B.active) (hm : m = 1) :
    q.I ≤ B.deep q.H ↔ p.I ≤ B.deep p.H := by
  rw [h.expands.ideal_one hm, Border.deep, h.space,
    sup_assoc, sup_eq_right.mpr (B.le_zone hi)]
  exact sup_le_iff.trans (and_iff_left ((Ideal.pow_le_self m.ne_zero).trans
    ((B.le_zone hi).trans (le_sup_right.trans le_sup_left))))

lemma bad (hm : gentle → m = 1) :
    q.Bad B gentle ↔ p.Bad B gentle ∧ i ∈ B.active := by
  rw [Bad, h.hit]
  exact ⟨fun ⟨⟨a, hi⟩, d⟩ => ⟨⟨a, fun hg => (h.deep_iff hi (hm hg)).mp (d hg)⟩, hi⟩,
    fun ⟨⟨a, d⟩, hi⟩ => ⟨⟨a, hi⟩, fun hg => (h.deep_iff hi (hm hg)).mpr (d hg)⟩⟩

lemma permit (hm : gentle → m = 1) (hc : Neat C)
    (ok : q.Permitted B gentle C) : p.Permitted B gentle C := by
  obtain ⟨a, hi⟩ := (h.accept hc).mp ok.accept
  exact ⟨a, fun hb ne => (ne_top_of_le_ne_top ne hi (hb i)).elim,
    fun ne => ((h.bad hm).mp (ok.bad ne)).1⟩

end Wall

end Problem

end AbcDConjecture.Transcendence.Resolution
