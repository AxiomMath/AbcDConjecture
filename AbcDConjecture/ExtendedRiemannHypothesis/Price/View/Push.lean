/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.ExtendedRiemannHypothesis.Price.View.Basic
public import AbcDConjecture.ExtendedRiemannHypothesis.Price.View.Expansion
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Pushforward and expansion identities
-/

@[expose] public section

open AbcDConjecture.Transcendence.Tensor

namespace AbcDConjecture.ExtendedRiemannHypothesis.View

variable {X Y Z X' Y' K : Type}

section
variable [AddCommMonoid K]

theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

@[simp]
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]

theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩
    fun z h => (h (Subtype.ext (hf z.2))).elim

@[simp]
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]

end

section
variable [CommSemiring K]

theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

end

/-! ## Expansion -/

variable {S : Type}

@[simp]
theorem comap_encode [Finite X] (V : View S X) :
    V.layout.view.comap V.encode = V := by
  ext; simp

@[simp]
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩

section
variable [AddCommMonoid K]

@[simp]
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _

variable [Finite X]

end

end AbcDConjecture.ExtendedRiemannHypothesis.View
