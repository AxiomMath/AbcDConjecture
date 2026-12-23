/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Zeros
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Lifting a rational point to a place

View the coordinate ring of the chart as a subring of the function field. A valuation ring
containing it can be chosen so that every element in the kernel of evaluation is a nonunit.
If the valuation ring is proper, its place has the prescribed residues. Otherwise every
coordinate is constant, so any place works.
-/

namespace AbcDConjecture.Vojta.Unbounded.Four

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] [IsCurve k F]

private theorem exists_extends_subalgebra [PlaceTheory.{u, v} k] (hne : Nonempty (Place k F))
    (A : Subalgebra k F) (f : A →ₐ[k] k) :
    ∃ P : Place k F, ∀ x : A, P.Reg (x : F) ∧ P.res (x : F) = f x := by
  let I : Ideal A.toSubring := RingHom.ker f.toRingHom
  obtain ⟨V, hA, hI⟩ := I.image_subset_nonunits_valuationSubring (RingHom.ker_ne_top _)
  have hv (x : A) : (x : F) - algebraMap k F (f x) ∈ V.nonunits :=
    hI ⟨x - algebraMap k A (f x), by change f _ = 0; simp, rfl⟩
  by_cases ht : V = ⊤
  · obtain ⟨P⟩ := hne
    refine ⟨P, fun x ↦ ?_⟩
    have eq := (V.mem_nonunits_iff_or.mp (hv x)).resolve_right (by rw [ht]; simp)
    rw [sub_eq_zero.mp eq]
    exact ⟨P.reg_algebraMap _, P.res_algebraMap _⟩
  obtain ⟨P, hP⟩ := place_of_not_top (k := k) V ht (fun c ↦ hA (A.algebraMap_mem c))
  refine ⟨P, fun x ↦ ⟨(hP _).mpr (hA x.property), P.res_eq_of_van_sub ?_⟩⟩
  refine (V.mem_nonunits_iff_or.mp (hv x)).imp id fun hi ↦ ?_
  exact lt_of_not_ge fun h ↦ hi ((hP _).mp (P.reg_inv_iff.mpr h))

/-- Every rational evaluation on a subalgebra of a geometric curve field is induced
by a place regular on the subalgebra. -/
public theorem exists_extends [CharZero k] [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    (i : A →ₐ[k] F) (hi : Function.Injective i) (f : A →ₐ[k] k) :
    ∃ P : Place k F, ∀ x, P.Reg (i x) ∧ P.res (i x) = f x := by
  have : DivisorTheory.{u, v} k := FunctionField.divisorTheory
  let e := AlgEquiv.ofInjective i hi
  obtain ⟨P, hP⟩ := exists_extends_subalgebra (nonempty_place (k := k) F) i.range
    (f.comp e.symm.toAlgHom)
  exact ⟨P, fun x ↦ by simpa [e] using hP (e x)⟩

end AbcDConjecture.Vojta.Unbounded.Four
