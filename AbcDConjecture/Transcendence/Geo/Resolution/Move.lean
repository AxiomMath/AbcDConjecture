/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.Modulo
import AbcDConjecture.Transcendence.Geo.Resolution.IdealGenerators
import AbcDConjecture.Transcendence.Geo.Smooth.Basic

/-!
# Local moves

A single permissible modification of the ambient space,
as seen between two places. For testing purposes this can
also be passive (`C = ⊤`), increasing dimension or localizing.

The strict transform of a subspace containing the center and the transformation of clean flags.
Permissibility of the center relative to a resolution problem is a separate condition.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.Resolution

open AbcDConjecture AbcDConjecture.AlgebraicGeometry
local notation "gen " z:arg => Ideal.span (Set.range z)
local notation "van " a:arg => Ideal.span ({a} : Set _)

variable {k : Type} [Field k] [CharZero k]

structure Move (P Q : Place k) where
  C : Ideal P.A
  φ : P.A →+* Q.A
  neat : Neat C
  scalar : φ.comp P.scalar = Q.scalar
  passive : C = ⊤ → ∀ {ι : Type} [Finite ι] {z}, P.Coord z → Q.Coord (φ ∘ z : ι → Q.A)
  isLocal : C ≠ ⊤ → IsLocalHom φ
  changeCoord : C ≠ ⊤ → ∀ {ι κ : Type} [Finite ι] [Finite κ]
    {z : ι → P.A} {w : κ → P.A}, P.Coord (Sum.elim z w) → gen z = C →
    ∃ (i : ι) (v : ι → Q.A),
      Q.Coord (Sum.elim v (φ ∘ w)) ∧ van (v i) = C.map φ ∧ φ (z i) = v i ∧
      ∀ j, j ≠ i → φ (z j) = v i * v j

namespace Move

variable {P Q : Place k} (s : Move P Q)
  {H I J K : Ideal P.A} {c d : ℕ}

def E : Ideal Q.A := s.C.map s.φ

def strict (H : Ideal P.A) : Ideal Q.A :=
  (H.map s.φ).colon s.E

lemma E_passive (h : s.C = ⊤) : s.E = ⊤ := by rw [E, h, Ideal.map_top]

lemma map_proper [IsLocalHom s.φ] (ne : I ≠ ⊤) : I.map s.φ ≠ ⊤ :=
  le_m_iff.mp ((Ideal.map_mono (IsLocalRing.le_maximalIdeal ne)).trans
    (IsLocalRing.map_maximalIdeal_le _))

lemma E_proper (h : s.C ≠ ⊤) : s.E ≠ ⊤ :=
  letI := s.isLocal h
  s.map_proper h

lemma clean_E : Clean s.E 1 := by
  by_cases h : s.C = ⊤
  · rw [s.E_passive h]; exact clean_top
  obtain ⟨_, hc⟩ := s.neat
  obtain ⟨z, hz, e⟩ := hc h
  obtain ⟨_, hw⟩ := hz.exists_chart
  obtain ⟨i, v, hv, eq, _, _⟩ := s.changeCoord h hw.coord e
  have hi : Q.Coord (fun _ : Unit => v i) :=
    Scheme.Hom.Coord.restrict hv (Function.injective_of_subsingleton (fun _ : Unit => Sum.inl i))
  rw [E, ← eq]
  simpa only [Set.range_const, Nat.card_unique] using hi.clean

lemma cuts_E : Cuts ⊥ s.E := s.clean_E.cuts_bot

lemma exists_generator : ∃ e, van e = s.E := s.clean_E.exists_generator

lemma strict_passive (h : s.C = ⊤) : s.strict H = H.map s.φ := by
  rw [strict, s.E_passive h, Submodule.top_coe, Submodule.colon_univ]

lemma map_le_strict : H.map s.φ ≤ s.strict H := Ideal.le_colon

lemma strict_mono (h : H ≤ I) : s.strict H ≤ s.strict I :=
  Submodule.colon_mono (Ideal.map_mono h) le_rfl

lemma map_eq (le : H ≤ s.C) : H.map s.φ = s.E * s.strict H := by
  have := (s.cuts_E.factor ((Ideal.map_mono (f := s.φ) le).trans le_sup_right)).bot
  rwa [bot_sup_eq] at this

lemma strict_center : s.strict s.C = ⊤ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le_rfl, Ideal.mul_top]; rfl

lemma strict_bot : s.strict ⊥ = ⊥ := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq bot_le, Ideal.map_bot]
  simp

lemma strict_top : s.strict ⊤ = ⊤ :=
  top_unique (s.strict_center.ge.trans (s.strict_mono le_top))

lemma proper_of_strict (hne : s.strict H ≠ ⊤) : H ≠ ⊤ :=
  fun e => hne (e ▸ s.strict_top)

lemma strict_sup (hi : I ≤ s.C) (hj : J ≤ s.C) :
    s.strict (I ⊔ J) = s.strict I ⊔ s.strict J := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq (sup_le hi hj), Ideal.map_sup, Ideal.mul_sup, ← s.map_eq hi, ← s.map_eq hj]

lemma strict_van {t : P.A} {e t' : Q.A} (ht : t ∈ s.C) (he : van e = s.E)
    (eq : s.φ t = e * t') : s.strict (van t) = van t' := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq ((Ideal.span_singleton_le_iff_mem _).mpr ht), Ideal.map_span,
    Set.image_singleton, eq, ← Ideal.span_singleton_mul_span_singleton, he]

lemma exists_ratio {t : P.A} (ht : t ∈ s.C) {e : Q.A} (he : van e = s.E) :
    ∃ t', s.φ t = e * t' :=
  Ideal.mem_span_singleton.mp (by rw [he]; exact Ideal.mem_map_of_mem _ ht)

lemma strict_gen {ι : Type} {z : ι → P.A} (le : gen z ≤ s.C)
    {e : Q.A} (he : van e = s.E) {v : ι → Q.A}
    (eq : ∀ i, s.φ (z i) = e * v i) :
    s.strict (gen z) = gen v := by
  apply s.cuts_E.cancel_eq
  rw [← s.map_eq le, map_gen, ← he]
  apply le_antisymm
  · apply gen_le.mpr
    intro i
    rw [Function.comp_apply, eq]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      (Ideal.subset_span (Set.mem_range_self i))
  · rw [mul_comm, ← le_colon_iff]
    refine gen_le.mpr fun i => Ideal.mem_colon_span_singleton.mpr ?_
    rw [mul_comm, ← eq]
    exact Ideal.subset_span (Set.mem_range_self i)

lemma passive_clean (hs : s.C = ⊤) (h : Clean H c) : Clean (H.map s.φ) c := by
  by_cases he : H = ⊤
  · rw [he, Ideal.map_top]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  rw [map_gen]; exact (s.passive hs hz).clean_fin

private lemma coord_pick {ι κ τ : Type} {v : ι ⊕ κ → Q.A} {w : τ → Q.A}
    (h : Q.Coord (Sum.elim v w)) (i : κ) :
    Q.Coord (Sum.elim (Sum.elim (v ∘ Sum.inl) w) (fun _ : Unit => v (.inr i))) := by
  let f : (ι ⊕ τ) ⊕ Unit → (ι ⊕ κ) ⊕ τ :=
    Sum.elim (Sum.elim (fun x => .inl (.inl x)) Sum.inr)
      (fun _ => .inl (.inr i))
  have inj : Function.Injective f := by
    rintro ((_|_)|⟨⟩) ((_|_)|⟨⟩) <;> simp [f]
  have eq : Sum.elim (Sum.elim (v ∘ Sum.inl) w) (fun _ : Unit => v (.inr i)) =
      Sum.elim v w ∘ f := by
    funext x
    rcases x with ((_|_)|⟨⟩) <;> rfl
  exact eq.symm ▸ h.restrict inj

/-- Strict transform of a subspace containing the center,
together with transversal parameters and the exceptional divisor. -/
lemma transverse {r : ℕ} (hc : Clean s.C r) (le : H ≤ s.C)
    (h : Clean H c) (j : Clean J d)
    (hj : Clean (H ⊔ J) (c + d)) (cj : Clean (s.C ⊔ J) (r + d)) :
    Clean (s.strict H ⊔ J.map s.φ) (c + d) ∧
      Clean ((s.strict H ⊔ J.map s.φ) ⊔ s.E) (c + d + 1) := by
  by_cases hs : s.C = ⊤
  · rw [s.strict_passive hs, ← Ideal.map_sup, s.E_passive hs, sup_top_eq]
    exact ⟨s.passive_clean hs hj, clean_top⟩
  by_cases ej : J = ⊤
  · rw [ej, Ideal.map_top, sup_top_eq, top_sup_eq]; exact ⟨clean_top, clean_top⟩
  obtain ⟨z, hz, rfl⟩ := h (fun eq => hs (top_le_iff.mp (eq ▸ le)))
  obtain ⟨κ, _, t, card, eq, _⟩ := hc.extend hs hz le
  have et : gen (Sum.elim z t) = s.C := (gen_elim ..).trans eq
  obtain ⟨w, _, rfl⟩ := j ej
  have hzw : P.Coord (Sum.elim (Sum.elim z t) w) :=
    cj.coord (sup_proper hs ej) (by rw [gen_elim, et])
      (by rw [Nat.card_sum, Nat.card_sum, card, Nat.card_fin])
  obtain ⟨(i|i), v, hv, he, hi, he'⟩ := s.changeCoord hs hzw et
  · -- a defining equation of H is exceptional: strict H is empty.
    have : s.strict (gen z) = ⊤ := by
      apply s.cuts_E.cancel_eq
      rw [← s.map_eq le, Ideal.mul_top]
      refine le_antisymm (Ideal.map_mono le) ?_
      rw [E, ← he, ← hi]
      exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i)))
    rw [this, top_sup_eq, top_sup_eq]
    exact ⟨clean_top, clean_top⟩
  · let v' := v ∘ Sum.inl
    have ht : s.strict (gen z) = gen v' :=
      s.strict_gen le he fun i' => he' (.inl i') (by simp)
    rw [ht, map_gen, E, ← he]
    have h' := coord_pick hv i
    constructor
    · have hz : Q.Coord (Sum.elim v' (s.φ ∘ w)) := h'.restrict Sum.inl_injective
      simpa only [gen_elim, Nat.card_sum, Nat.card_fin] using hz.clean
    · simpa only [gen_elim, Set.range_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using
        h'.clean

lemma clean_pair (h : Clean H c) (le : H ≤ s.C) :
    Clean (s.strict H) c ∧ Clean (s.strict H ⊔ s.E) (c + 1) := by
  obtain ⟨_, hc⟩ := s.neat
  simpa only [Ideal.map_bot, sup_bot_eq, add_zero] using
    s.transverse hc le h clean_bot (by simpa) (by simpa)

lemma clean_strict (h : Clean H c) (le : H ≤ s.C) : Clean (s.strict H) c :=
  (s.clean_pair h le).1

lemma neat_strict (h : Neat H) (le : H ≤ s.C) : Neat (s.strict H) :=
  let ⟨_, hh⟩ := h
  (s.clean_strict hh le).neat

lemma cuts_strict (h : Neat H) (le : H ≤ s.C) : Cuts (s.strict H) s.E :=
  let ⟨_, h⟩ := h
  let ⟨h', h''⟩ := s.clean_pair h le
  h'.cuts s.clean_E h''

lemma grade_E (hs : s.C ≠ ⊤) (h : Neat H) (le : H ≤ s.C)
    (ne : s.strict H ≠ ⊤) :
    Grade (s.strict H) Q.m 1 s.E := by
  obtain ⟨_, h⟩ := h
  obtain ⟨h', h''⟩ := s.clean_pair h le
  obtain ⟨e, he⟩ := s.exists_generator
  have hm : e ∈ Q.m := IsLocalRing.le_maximalIdeal (s.E_proper hs)
    ((Ideal.span_singleton_le_iff_mem _).mp he.le)
  rw [← he] at h'' ⊢
  exact grade_span_singleton.mpr (h'.sharp_section h'' (IsLocalRing.le_maximalIdeal ne)
    (IsLocalRing.maximalIdeal.isMaximal Q.A).ne_top hm)

/-! ## Controlled transform -/

def ctrl (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) : Ideal Q.A :=
  (s.strict H ⊔ I.map s.φ).colon (↑(s.E ^ n) : Set Q.A)

/-- Transformation law (doesn't require adding the subspace ideal). -/
def Carries (H : Ideal P.A) (n : ℕ) (I : Ideal P.A) (I' : Ideal Q.A) : Prop :=
  Same (s.strict H) (I.map s.φ) (s.E ^ n * I')

variable {n m : ℕ} {I' J' : Ideal Q.A}

lemma ctrl_passive (hs : s.C = ⊤) (hi : H ≤ I) :
    s.ctrl H n I = I.map s.φ := by
  rw [ctrl, s.strict_passive hs, sup_eq_right.mpr (Ideal.map_mono hi), s.E_passive hs,
    ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top, Submodule.top_coe, Submodule.colon_univ]

lemma le_ctrl : s.strict H ≤ s.ctrl H n I :=
  le_sup_left.trans Ideal.le_colon

lemma map_le_ctrl : I.map s.φ ≤ s.ctrl H n I :=
  le_sup_right.trans Ideal.le_colon

lemma ctrl_top : s.ctrl H n ⊤ = ⊤ :=
  top_unique ((Ideal.map_top _).ge.trans s.map_le_ctrl)

lemma ctrl_mono (hi : I ≤ J) : s.ctrl H n I ≤ s.ctrl H n J :=
  Submodule.colon_mono (sup_le_sup le_rfl (Ideal.map_mono hi)) le_rfl

lemma carries_ctrl (hi : I ≤ fil H s.C n) :
    s.Carries H n I (s.ctrl H n I) := by
  obtain ⟨e, he⟩ := (s.cuts_E.pow n).exists_generator
  unfold Carries ctrl
  rw [← he]
  apply factor_van
  rw [he]
  refine (Ideal.map_mono hi).trans ?_
  rw [fil, Ideal.map_sup, Ideal.map_pow]
  exact sup_le_sup s.map_le_strict le_rfl

lemma carries_strict (hi : I ≤ s.C) : s.Carries H 1 I (s.strict I) := by
  unfold Carries; rw [pow_one, s.map_eq hi]

lemma carries_map : s.Carries H 0 I (I.map s.φ) := by
  unfold Carries; rw [pow_zero, one_mul]

namespace Carries

variable {s}

lemma same (hc : s.Carries H n I I') : Same (s.strict H) (I.map s.φ) (s.E ^ n * I') := hc

lemma mono (hc : s.Carries H n I I') (h : H ≤ K) : s.Carries K n I I' :=
  hc.same.mono (s.strict_mono h)

lemma change (hc : s.Carries H n I I')
    (h : Same H I J) (h' : Same (s.strict H) I' J') :
    s.Carries H n J J' :=
  ((h.symm.map s.φ).mono s.map_le_strict).trans (hc.same.trans (h'.mul_left _))

lemma mul (hc : s.Carries H n I I') (hc' : s.Carries H m J J') :
    s.Carries H (n + m) (I * J) (I'*J') := by
  unfold Carries
  rw [Ideal.map_mul, pow_add, mul_mul_mul_comm]
  exact hc.same.mul hc'.same

lemma pow (hc : s.Carries H n I I') (r : ℕ) :
    s.Carries H (r * n) (I ^ r) (I'^r) := by
  unfold Carries
  rw [Ideal.map_pow, mul_comm r, pow_mul, ← mul_pow]
  exact hc.same.pow _

lemma sup (hc : s.Carries H n I I') (hc' : s.Carries H n J J') :
    s.Carries H n (I ⊔ J) (I' ⊔ J') := by
  unfold Carries
  rw [Ideal.map_sup, Ideal.mul_sup]
  exact hc.same.sup hc'.same

lemma finset_sup {ι : Type} (t : Finset ι)
    (I : ι → Ideal P.A) (I' : ι → Ideal Q.A)
    (hc : ∀ i ∈ t, s.Carries H n (I i) (I' i)) :
    s.Carries H n (t.sup I) (t.sup I') := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Carries, Same]
  | insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (hc i (by simp)).sup (ih fun j hj => hc j (Finset.mem_insert_of_mem hj))

lemma ctrl_eq (hc : s.Carries H n I I') (h : Neat H) (le : H ≤ s.C) :
    s.ctrl H n I = s.strict H ⊔ I' := by
  unfold Carries Same at hc
  rw [ctrl, hc, ((s.cuts_strict h le).pow n).quot_mul]

lemma drop (hc : s.Carries H n I I') (hm : m ≤ n) :
    s.Carries H m I (s.E ^ (n-m) * I') := by
  unfold Carries
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  exact hc

end Carries

/-! ## Compatibility with clean orders -/

/-- Transform a center bound along an intermediate smooth ideal. -/
lemma ctrl_le_fil (h : Neat H) (le : H ≤ s.C)
    (hj : J ≤ s.C) (hi : I ≤ fil H J n) :
    s.ctrl H n I ≤ fil (s.strict H) (s.strict J) n := by
  have hc : s.Carries H n (fil H J n) (s.strict J ^ n) := by
    rw [fil]
    apply Carries.change (I := J ^ n) (I' := s.strict J ^ n)
    · simpa only [mul_one] using (s.carries_strict (H := H) hj).pow n
    · exact Same.add_left
    · rfl
  exact (s.ctrl_mono hi).trans (hc.ctrl_eq h le).le

end Move

end AbcDConjecture.Transcendence.Resolution
