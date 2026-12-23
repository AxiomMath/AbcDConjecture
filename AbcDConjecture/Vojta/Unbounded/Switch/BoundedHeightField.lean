/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Ultrafield.Basic
public import AbcDConjecture.Vojta.Geometry.Ultrafield.BoundedHeight
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Basic

/-! # The bounded-height field for interpolation

The joint radical inequality for generic sequences allows a variable rate of the field cost
(`NegligibleFieldCost`). Its exceptional locus is uniform in the cost exponents.
-/

public section

noncomputable section

namespace AbcDConjecture.Vojta.Unbounded.Switch

open AbcDConjecture.Vojta.Geometry Filter

/-- The working field `K` consists of sequences with heights `O(H)` in the varying number fields.
-/
structure Stage where
  ι : Type
  F : ι → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  u : Ultrafilter ι
  H : ι → ℝ
  tends : Tendsto H u atTop

attribute [instance] Stage.field Stage.numberField

namespace Stage

variable (s : Stage)

/-- Working field. -/
def K : Type := Ultrafield.bddHeight (F := s.F) s.tends

@[no_expose] instance : Field s.K :=
  (inferInstance : Field (Ultrafield.bddHeight (F := s.F) s.tends))

def inc : s.K →+* Ultrafield s.u s.F :=
  (Ultrafield.bddHeight (F := s.F) s.tends).subtype

/-- A choice of representative sequence for an element of the bounded-height field. -/
@[expose] def ev (x : s.K) : ∀ i, s.F i :=
  (s.inc x).rep

instance : CharZero s.K :=
  (inferInstance : CharZero (Ultrafield.bddHeight (F := s.F) s.tends))

lemma inc_range {x} :
    (∃ y, s.inc y = x) ↔ ∃ C, ∀ᶠ i in s.u,
      NumberField.absLogHeight₁ (x.rep i) ≤ C * s.H i :=
  ⟨by rintro ⟨y, rfl⟩; exact (Ultrafield.mem_bddHeight (h := s.tends)).mp y.property,
    fun h => ⟨⟨x, Ultrafield.mem_bddHeight.mpr h⟩, rfl⟩⟩

end Stage
end AbcDConjecture.Vojta.Unbounded.Switch
