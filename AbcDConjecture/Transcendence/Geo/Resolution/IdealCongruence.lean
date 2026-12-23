/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Resolution.IdealFiltration
public import Mathlib.RingTheory.Ideal.Colon

/-! # Ideal congruence and cancellation of Cartier factors

`Same H I J` asserts that `I` and `J` have the same image modulo `H`. If a principal
ideal `E` cuts out a Cartier divisor modulo `H`, then it can be cancelled in congruences.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.Resolution

variable {R : Type*} [CommRing R] {H G I J I' J' : Ideal R}

/-- Equality of ideals after adding `H` on both sides. -/
def Same (H I J : Ideal R) : Prop := H ⊔ I = H ⊔ J

namespace Same

@[refl] lemma refl : Same H I I := rfl
@[symm] lemma symm (e : Same H I J) : Same H J I := Eq.symm e
lemma trans (e : Same H I J) (e' : Same H J I') : Same H I I' := Eq.trans e e'

lemma of_eq (e : I = J) : Same H I J := by rw [e]

lemma mono (e : Same H I J) (h : H ≤ G) : Same G I J := by
  unfold Same at *
  rw [← sup_eq_left.mpr h, sup_assoc, sup_assoc, e]

lemma le_iff (e : Same H I J) (h : H ≤ G) : I ≤ G ↔ J ≤ G := by
  simpa [sup_le_iff, h] using Iff.of_eq (congrArg (· ≤ G) e)

lemma le (e : Same H I J) : I ≤ H ⊔ J := le_sup_right.trans (Eq.le e)

lemma of_le (h : I ≤ H ⊔ J) (h' : J ≤ H ⊔ I) : Same H I J :=
  le_antisymm (sup_le le_sup_left h) (sup_le le_sup_left h')

lemma add_left : Same H I (H ⊔ I) := of_le
  (le_sup_right.trans le_sup_right) le_rfl

lemma eq (e : Same H I J) (h : H ≤ I) (h' : H ≤ J) : I = J := by
  unfold Same at e
  rwa [sup_eq_right.mpr h, sup_eq_right.mpr h'] at e

lemma bot (e : Same ⊥ I J) : I = J := e.eq bot_le bot_le

lemma sup (e : Same H I J) (e' : Same H I' J') : Same H (I ⊔ I') (J ⊔ J') := by
  unfold Same at *
  rw [← sup_assoc, e, sup_right_comm H J, e', sup_right_comm H J', sup_assoc]

lemma mul_right (e : Same H I J) (I' : Ideal R) : Same H (I * I') (J * I') := by
  have := congrArg (fun K => H ⊔ K * I') e
  simpa only [Same, Ideal.sup_mul, ← sup_assoc,
    sup_eq_left.mpr (Ideal.mul_le_left : H * I' ≤ H)] using this

lemma mul_left (e : Same H I J) (I' : Ideal R) : Same H (I' * I) (I' * J) := by
  rw [mul_comm, mul_comm I']; exact e.mul_right _

lemma mul (e : Same H I J) (e' : Same H I' J') : Same H (I * I') (J * J') :=
  (e.mul_right _).trans (e'.mul_left _)

lemma pow (e : Same H I J) (n : ℕ) : Same H (I ^ n) (J ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul e

lemma map {S : Type*} [CommRing S] (e : Same H I J) (f : R →+* S) :
    Same (H.map f) (I.map f) (J.map f) := by
  unfold Same at *
  rw [← Ideal.map_sup, ← Ideal.map_sup, e]

section

variable {C : Ideal R} {n : ℕ}

lemma fil_iff (e : Same H I J) : I ≤ fil H C n ↔ J ≤ fil H C n :=
  e.le_iff le_sup_left

end

end Same

variable {E : Ideal R} {a t : R}

lemma le_colon_iff {K : Ideal R} : K ≤ I.colon J ↔ K * J ≤ I :=
  ⟨fun h ↦ Ideal.mul_le.mpr fun _ ha _ hb ↦ Submodule.mem_colon.mp (h ha) _ hb,
    fun h _ ha ↦ Submodule.mem_colon.mpr fun _ hb ↦ h (Ideal.mul_mem_mul ha hb)⟩

lemma colon_mul_le : I.colon J * J ≤ I := le_colon_iff.mp le_rfl

/-- An ambient principal ideal that cuts out a divisor modulo H. -/
def Cuts (H E : Ideal R) : Prop :=
  (∃ e, Ideal.span {e} = E) ∧ H.colon E ≤ H

private lemma mem_colon_generator : a ∈ I.colon (Ideal.span {t}) ↔ t * a ∈ I := by
  rw [Ideal.mem_colon_span_singleton, mul_comm]

lemma factor_van (h : I ≤ H ⊔ Ideal.span {t}) :
    Same H I (Ideal.span {t} * (H ⊔ I).colon (Ideal.span {t})) := by
  refine Same.of_le ?_ (by rw [mul_comm]; exact colon_mul_le)
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (h hx)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  refine Submodule.mem_sup.mpr
    ⟨_, ha, _, Ideal.mem_span_singleton_mul.mpr ⟨c, mem_colon_generator.mpr ?_, rfl⟩, rfl⟩
  exact ((H ⊔ I).add_mem_iff_right (Submodule.mem_sup_left ha)).mp (Submodule.mem_sup_right hx)

namespace Cuts

lemma of_van (h : ∀ x, t * x ∈ H → x ∈ H) : Cuts H (Ideal.span {t}) :=
  ⟨⟨_, rfl⟩, fun x hx => h x (mem_colon_generator.mp hx)⟩

lemma of_prime (he : ∃ t, Ideal.span {t} = E)
    (hp : H ≠ ⊤ → H.IsPrime) (hn : H ≠ ⊤ → ¬ E ≤ H) : Cuts H E := by
  obtain ⟨t, rfl⟩ := he
  apply of_van
  by_cases ne : H = ⊤
  · subst H; exact fun _ _ => trivial
  exact fun _ hx => ((hp ne).mem_or_mem hx).resolve_left fun ht =>
    hn ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))

lemma exists_generator (h : Cuts H E) : ∃ t, Ideal.span {t} = E := h.1

lemma cancel_mem (h : Cuts H E) (e : Ideal.span {t} = E) (ha : t * a ∈ H) : a ∈ H := by
  subst E; exact h.2 (mem_colon_generator.mpr ha)

lemma mul_mem_iff (h : Cuts H E) (e : Ideal.span {t} = E) :
    t * a ∈ H ⊔ E * I ↔ a ∈ H ⊔ I := by
  subst E
  constructor
  · intro ha
    obtain ⟨x, hx, y, hy, eq⟩ := Submodule.mem_sup.mp ha
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    refine Submodule.mem_sup.mpr
      ⟨a - z, h.cancel_mem rfl ?_, z, hz, sub_add_cancel _ _⟩
    rwa [mul_sub, ← eq, add_sub_cancel_right]
  · intro ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    exact Submodule.mem_sup.mpr ⟨t * x, H.mul_mem_left _ hx, t * y,
      Ideal.mem_span_singleton_mul.mpr ⟨y, hy, rfl⟩, (mul_add ..).symm⟩

lemma factor (h : Cuts H E) (hi : I ≤ H ⊔ E) : Same H I (E * (H ⊔ I).colon E) := by
  obtain ⟨t, rfl⟩ := h.1; exact factor_van hi

lemma quot_mul (h : Cuts H E) (I : Ideal R) : (H ⊔ E * I).colon E = H ⊔ I := by
  obtain ⟨t, rfl⟩ := h.1
  exact Ideal.ext fun _ => mem_colon_generator.trans (h.mul_mem_iff rfl)

lemma cancel_le (h : Cuts H E) (hi : E * I ≤ H ⊔ E * J) : I ≤ H ⊔ J := by
  rw [← h.quot_mul, le_colon_iff, mul_comm I]
  exact hi

lemma cancel (h : Cuts H E) (e : Same H (E * I) (E * J)) : Same H I J :=
  Same.of_le (h.cancel_le e.le) (h.cancel_le e.symm.le)

lemma cancel_eq (h : Cuts ⊥ E) (e : E * I = E * J) : I = J :=
  (h.cancel (Same.of_eq e)).bot

lemma mul (h : Cuts H I) (h' : Cuts H J) : Cuts H (I * J) := by
  obtain ⟨x, rfl⟩ := h.1
  obtain ⟨y, rfl⟩ := h'.1
  rw [Ideal.span_singleton_mul_span_singleton]
  apply of_van
  intro a ha
  rw [mul_assoc] at ha
  exact h'.cancel_mem rfl (h.cancel_mem rfl ha)

lemma top : Cuts H ⊤ := by
  rw [← Ideal.span_singleton_one (α := R)]; apply of_van; simp

lemma one : Cuts H 1 := by rw [Ideal.one_eq_top]; exact top

lemma pow (h : Cuts H E) (n : ℕ) : Cuts H (E ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma prod {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (h : ∀ i ∈ s, Cuts H (I i)) :
    Cuts H (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Cuts

end AbcDConjecture.Transcendence.Resolution
