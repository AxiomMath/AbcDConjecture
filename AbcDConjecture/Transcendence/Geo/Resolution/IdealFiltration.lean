/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Order.BoundedOrder.Lattice
import Mathlib.Order.Defs.Lattice

/-!
# Ideal powers modulo an ideal

For ideals `H` and `C`, `fil H C n` is `H ⊔ C ^ n`. When `H ≤ C`, this is the
filtration by powers of the image of `C` modulo `H`, pulled back to the ambient ring.
`Sharp H C n a` means that `a` belongs to the `n`th step but not the next.
-/

@[expose] public section

namespace AbcDConjecture.Transcendence.Resolution

variable {R S : Type*} [CommRing R] [CommRing S]
variable {H C I J : Ideal R} {a b : R} {n m : ℕ}

/-- The `n`th step of the `C`-adic filtration modulo `H`. -/
def fil (H C : Ideal R) (n : ℕ) : Ideal R :=
  H ⊔ C ^ n

/-- Exact order `n` in the filtration of powers of `C` modulo `H`. -/
structure Sharp (H C : Ideal R) (n : ℕ) (a : R) : Prop where
  mem : a ∈ fil H C n
  notMem : a ∉ fil H C (n + 1)

lemma fil_zero : fil H C 0 = ⊤ := by
  rw [fil, pow_zero, Ideal.one_eq_top, sup_top_eq]

lemma fil_top_right : fil H ⊤ n = ⊤ := by
  rw [fil, Ideal.top_pow, sup_top_eq]

lemma fil_one (le : H ≤ C) : fil H C 1 = C := by
  rw [fil, pow_one, sup_eq_right.mpr le]

lemma fil_anti (h : n ≤ m) : fil H C m ≤ fil H C n :=
  sup_le_sup le_rfl (Ideal.pow_le_pow_right h)

lemma fil_mem_weaken (h : n ≤ m) (ha : a ∈ fil H C m) : a ∈ fil H C n :=
  fil_anti h ha

lemma fil_le (le : H ≤ C) (hn : 0 < n) : fil H C n ≤ C :=
  (fil_anti hn).trans (fil_one le).le

lemma fil_mono (h : H ≤ I) (c : C ≤ J) : fil H C n ≤ fil I J n :=
  sup_le_sup h (Ideal.pow_right_mono c n)

/-- Products of filtration steps lie in the step indexed by the sum of their indices. -/
lemma fil_mul : fil H C n * fil H C m ≤ fil H C (n + m) := by
  have hleft : H * (H ⊔ C ^ m) ≤ H := Ideal.mul_le_left
  have hright : C ^ n * H ≤ H := Ideal.mul_le_right
  unfold fil
  rw [Ideal.sup_mul, Ideal.mul_sup (C ^ n), pow_add]
  exact sup_le (hleft.trans le_sup_left) (sup_le (hright.trans le_sup_left) le_sup_right)

lemma mul_le_fil (hi : I ≤ fil H C n) (hj : J ≤ fil H C m) :
    I * J ≤ fil H C (n + m) :=
  (Ideal.mul_mono hi hj).trans fil_mul

lemma mul_mem_fil (ha : a ∈ fil H C n) (hb : b ∈ fil H C m) :
    a * b ∈ fil H C (n + m) :=
  fil_mul (Ideal.mul_mem_mul ha hb)

lemma power_le_fil (hi : I ≤ fil H C n) (r : ℕ) :
    I ^ r ≤ fil H C (r * n) := by
  induction r with
  | zero =>
    rw [zero_mul, fil_zero]
    exact le_top
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact mul_le_fil ih hi

lemma pow_mem_fil (ha : a ∈ fil H C n) (r : ℕ) :
    a ^ r ∈ fil H C (r * n) :=
  power_le_fil le_rfl r (Ideal.pow_mem_pow ha r)

lemma fil_succ : fil H C (n + 1) = H ⊔ C * fil H C n := by
  rw [fil, fil, pow_succ', Ideal.mul_sup, ← sup_assoc, Ideal.sup_mul_left_self]

lemma map_fil (f : R →+* S) : (fil H C n).map f = fil (H.map f) (C.map f) n := by
  rw [fil, fil, Ideal.map_sup, Ideal.map_pow]

lemma Sharp.proper (ha : Sharp H C n a) : C ≠ ⊤ := by
  intro e
  apply ha.notMem
  rw [e, fil_top_right]
  trivial

lemma Sharp.le_of_mem (ha : Sharp H C n a) (hm : a ∈ fil H C m) : m ≤ n :=
  not_lt.mp fun hn ↦ ha.notMem (fil_mem_weaken hn hm)

lemma sharp_zero_iff (le : H ≤ C) : Sharp H C 0 a ↔ a ∉ C := by
  constructor
  · intro h
    exact (fil_one le) ▸ h.notMem
  · intro h
    exact ⟨by rw [fil_zero]; trivial, by rwa [fil_one le]⟩

end AbcDConjecture.Transcendence.Resolution
