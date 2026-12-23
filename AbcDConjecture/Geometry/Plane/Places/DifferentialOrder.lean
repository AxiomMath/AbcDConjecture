/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Places
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Geometry.LogDet.FieldCoordinates
import AbcDConjecture.Geometry.LogDet.Uniformizer
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Derivation.Basic

/-! # Orders of rational differentials on curve function fields -/

public section

namespace AbcDConjecture.Plane

open Vojta.Unbounded.Four
open scoped IntermediateField

/-- In the basis given by the differential of a uniformizer, the coefficient of `dt` has
order one less than the order of `t` at a pole, or of `t` minus its residue at a finite value. -/
theorem differential_order_at_place {K F : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Field F] [Algebra K F] [IsCurve K F] (t : F) (ht : Nonconstant K t)
    (P : Place K F) (z : F) (hz : P.ord z = 1) :
    ∃ b : F, KaehlerDifferential.D K F t = b • KaehlerDifferential.D K F z ∧
      P.ord b = (P.value t).elim (P.ord t - 1)
        (fun a ↦ P.ord (t - algebraMap K F a) - 1) := by
  obtain ⟨δ, hδ, _, _, horder⟩ := LogDet.exists_uniformizer_derivation P z hz
  have hz_nc : Nonconstant K z := P.nonconstant_of_ord_ne (hz.trans_ne (by decide))
  let zs : Fin 1 → F := fun _ ↦ z
  have hi : AlgebraicIndependent K zs :=
    (algebraicIndependent_singleton_iff (0 : Fin 1)).mpr hz_nc.transcendental
  have hfinite : Module.Finite K⟮z⟯ F := hz_nc.finite
  have htb : IsTranscendenceBasis K zs := by
    apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
    rw [show Set.range zs = {z} from Set.range_const,
      ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite K⟮z⟯ F
  obtain ⟨B, hB, _⟩ := LogDet.field_coordinates zs htb (fun _ ↦ hz_nc.ne_zero)
  let d := KaehlerDifferential.D K F
  have hB₀ : B 0 = z⁻¹ • d z := hB 0
  have hdt : d t = (B.repr (d t) 0 * z⁻¹) • d z := by
    simpa only [Fin.sum_univ_one, hB₀, smul_smul] using (B.sum_repr (d t)).symm
  have hc := congrArg (fun ω ↦ δ.liftKaehlerDifferential ω) hdt
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, hδ, smul_eq_mul, mul_one] at hc
  refine ⟨δ t, hc.symm ▸ hdt, ?_⟩
  have := FunctionField.placeTheory (k := K)
  cases hv : P.value t with
  | none =>
    exact (horder t (P.value_eq_none_iff.mp hv).ne).2
  | some a =>
    have hne : t - algebraMap K F a ≠ 0 := sub_ne_zero.mpr (ht.ne a)
    have ha := (P.van_iff hne).mp (P.value_eq_iff_van.mp hv)
    simpa only [Option.elim, map_sub, Derivation.map_algebraMap, sub_zero] using
      (horder (t - algebraMap K F a) ha.ne').2

end AbcDConjecture.Plane
