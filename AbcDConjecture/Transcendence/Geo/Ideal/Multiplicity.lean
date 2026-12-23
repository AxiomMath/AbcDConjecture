/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Ideal.FG
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Length
import AbcDConjecture.Transcendence.Geo.Smooth.Dimension
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.LocalRing.Length

/-!
# Multiplicities for ideal sheaves

Colength in a stalk; finite precisely at a point outside support or generic
in support (locally noetherian case). Generic points in support of an
effective Cartier divisor have codimension one.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry.Scheme

open IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X}

lemma length_os_lt_top [IsLocallyNoetherian X] :
    Module.length (X.presheaf.stalk x) (X.presheaf.stalk x) < ⊤ ↔ IsMax x := by
  rw [lt_top_iff_ne_top, Module.length_ne_top_iff, ← isArtinianRing_iff_isFiniteLength]
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero,
    and_iff_right (inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))),
    Ring.krullDimLE_iff,
    show ringKrullDim (X.presheaf.stalk x) = Order.coheight x from ringKrullDim_stalk_eq_coheight x,
    ← WithBot.coe_natCast, WithBot.coe_le_coe, Nat.cast_zero,
    nonpos_iff_eq_zero, Order.coheight_eq_zero]

namespace IdealSheafData

def colength (I : X.IdealSheafData) (x : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ I.stalk x)

variable {I J : X.IdealSheafData}

lemma colength_pos : 0 < I.colength x ↔ x ∈ I.support := by
  rw [colength, Module.length_pos_iff, Ideal.Quotient.nontrivial_iff, mem_support_iff_stalk_ne_top]

lemma colength_eq_zero : I.colength x = 0 ↔ x ∉ I.support := by
  rw [← colength_pos, not_lt, nonpos_iff_eq_zero]

@[simp] lemma colength_top (x : X) : (⊤ : X.IdealSheafData).colength x = 0 :=
  colength_eq_zero.mpr (by rw [mem_support_iff_stalk_ne_top, stalk_top]; exact not_not_intro rfl)

end IdealSheafData

namespace Hom

variable (i : Y ⟶ X) [IsClosedImmersion i]

lemma mem_support_ker (x : X) : x ∈ i.ker.support ↔ x ∈ Set.range i := by
  change x ∈ (i.ker.support : Set X) ↔ _
  rw [i.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]

lemma _root_.AbcDConjecture.RingHom.length_quotient_ker {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    Module.length R (R ⧸ RingHom.ker f) = Module.length S S := by
  let := f.toAlgebra
  have hs : Function.Surjective (algebraMap R S) := hf
  exact (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R S) hs).toLinearEquiv.length_eq
    |>.trans (Module.length_eq_of_surjective hs)

lemma colength_ker (y : Y) :
    i.ker.colength (i y) = Module.length (Y.presheaf.stalk y) (Y.presheaf.stalk y) := by
  rw [colength,stalk_ker]
  exact RingHom.length_quotient_ker _ (SurjectiveOnStalks.stalkMap_surjective i y)

lemma coheight_of_cartier [IsLocallyNoetherian X] (h : i.ker.IsCartier) (y : Y) :
    Order.coheight (i y) = Order.coheight y + 1 := by
  have hs : Function.Surjective ((i.stalkMap y).hom) := SurjectiveOnStalks.stalkMap_surjective i y
  obtain ⟨a,ha,he⟩ := h.exists_stalk (i y)
  rw [stalk_ker] at he
  rw [← WithBot.coe_eq_coe, WithBot.coe_add, WithBot.coe_one]
  simp only [← ringKrullDim_stalk_eq_coheight]
  change ringKrullDim (X.presheaf.stalk (i y)) = ringKrullDim (Y.presheaf.stalk y) + 1
  rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hs), he]
  exact (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors ha
    (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ((i.stalkMap y).hom))
      (he.ge (Ideal.subset_span rfl)))).symm

end Hom

end AlgebraicGeometry.Scheme

end AbcDConjecture
