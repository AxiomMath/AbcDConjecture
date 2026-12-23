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
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Trace.Basic
import AbcDConjecture.ABC.Curve.Hurwitz.FiberDimension
import AbcDConjecture.ABC.Curve.Hurwitz.Filtration
import AbcDConjecture.ABC.Curve.Hurwitz.Reduction
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.AffineChart
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-! # Kernel of the specialized trace pairing -/

public section

open scoped BigOperators Polynomial

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four ABC.Curve.Hurwitz

attribute [local instance] FunctionField.placeTheory

private theorem ncard_fiber_eq_places {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [IsCurve k F] {t : F} (hnc : Nonconstant k t)
    (A : Subalgebra k F) (hA : ∀ f, f ∈ A ↔ ∀ P : Place k F, P.Reg t → P.Reg f)
    [Algebra k[X] A] (hX : ((algebraMap k[X] A .X : A) : F) = t) (a : k) :
    (fiber A a).ncard = Set.ncard {P : Place k F | P.value t = some a} := by
  -- The regularity description identifies `A` with the affine normalization.
  obtain ⟨B, _, _, _, hB⟩ := FunctionField.chart hnc
  have hBA : B = A := Subalgebra.ext fun z ↦ hB.mem_iff_reg.trans (hA z).symm
  subst B
  let S := {P : Place k F | P.value t = some a}
  have reg (p : S) : p.val.Reg t := (p.val.value_eq_some_iff.mp p.property).1
  let g (p : S) : fiber A a :=
    ⟨p.val.resHom.comp (Subalgebra.inclusion (hB.le_O (reg p))), by
      change p.val.res (parameter k A) = a
      rw [show (parameter k A : F) = t from hX]
      exact (p.val.value_eq_some_iff.mp p.property).2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro p q e
      exact Subtype.ext (hB.inj (reg p) (reg q) fun y ↦
        congrArg (fun f : fiber A a ↦ f.val y) e)
    · rintro ⟨f, hf⟩
      obtain ⟨P, hp, he⟩ := hB.of_hom f
      have hm : P.value t = some a := by
        refine P.value_eq_some_iff.mpr ⟨hp, ?_⟩
        rw [← hX, he]
        exact hf
      exact ⟨⟨P, hm⟩, Subtype.ext (AlgHom.ext he)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective g hg)).symm

/-- The specialized trace matrix has rank at most the number of places above the fibre. -/
theorem traceFiber_exists_kernel {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [IsCurve k F] (t : F) (hnc : Nonconstant k t)
    (A : Subalgebra k F) (hA : ∀ f, f ∈ A ↔ ∀ P : Place k F, P.Reg t → P.Reg f)
    [Algebra k[X] A] [IsScalarTower k k[X] A] (hX : ((algebraMap k[X] A .X : A) : F) = t)
    {N : ℕ} (b : Module.Basis (Fin N) k[X] A) (a : k) :
    ∃ U : Submodule k (Fin N → k),
      N - Set.ncard {P : Place k F | P.value t = some a} ≤ Module.finrank k U ∧
      ∀ v ∈ U, ((Algebra.traceMatrix k[X] b).map (Polynomial.eval a)).mulVec v = 0 := by
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  -- The affine fibre theorem identifies the trace radical in reduced basis coordinates.
  obtain ⟨-, W, hdim, hW⟩ := Local.fiber_dimension b a
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, ncard_fiber_eq_places hnc A hA hX a] at hdim
  refine ⟨W, by omega, ?_⟩
  intro v hv
  obtain ⟨z, rfl⟩ := Local.red_surjective b a v
  funext i
  have hzero : (Algebra.traceForm k[X] A z (b i)).eval a = 0 :=
    Polynomial.dvd_iff_isRoot.mp ((hW z).mp hv (b i))
  -- In the reduced basis coordinates, trace pairing with `b i` is the `i`-th matrix row.
  have hsum : ∑ j, Algebra.traceMatrix k[X] b i j * b.repr z j =
      Algebra.traceForm k[X] A z (b i) := by
    calc
      _ = ∑ j, Algebra.trace k[X] A ((b.repr z j • b j) * b i) := by
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, smul_mul_assoc, map_smul,
          smul_eq_mul, mul_comm (b i), mul_comm (b.repr z j)]
      _ = _ := by
        rw [← map_sum, ← Finset.sum_mul, b.sum_repr, Algebra.traceForm_apply]
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Local.red_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_mul] using
      (congrArg (Polynomial.eval a) hsum).trans hzero

end AbcDConjecture.LogDet
