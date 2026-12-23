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
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Discriminant
public import Mathlib.SetTheory.Cardinal.Finite
import AbcDConjecture.Geometry.LogDet.TraceFiber
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.AffineChart
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Degree
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-! # An upper bound on the discriminant and its fibrewise lower bounds -/

public section

open scoped BigOperators Polynomial IntermediateField

namespace AbcDConjecture.LogDet

open Vojta.Unbounded.Four
open Polynomial Module

private theorem det_natDegree_le {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι k[X]) (w : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ w i + w j) :
    M.det.natDegree ≤ 2 * ∑ i, w i := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ ≤ (∏ i, M (σ i) i).natDegree := Polynomial.natDegree_smul_le _ _
    _ ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i, (w (σ i) + w i) := Finset.sum_le_sum fun i _ ↦ h _ _
    _ = _ := by rw [Finset.sum_add_distrib, Equiv.sum_comp, two_mul]

private theorem discr_ne_zero_of_domain {k A ι : Type*} [Field k] [CharZero k]
    [CommRing A] [IsDomain A] [Algebra k[X] A] [Fintype ι] [DecidableEq ι]
    (b : Basis ι k[X] A) :
    Algebra.discr k[X] b ≠ 0 := by
  classical
  let R := k[X]
  let K := FractionRing R
  let L := FractionRing A
  let : Module.Finite R A := Module.Finite.of_basis b
  let : Module.Free R A := Module.Free.of_basis b
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have h := Algebra.discr_localizationLocalization (Rₘ := K) R (nonZeroDivisors R) L b
  rw [Algebra.discr_def, Algebra.traceMatrix_of_basis] at h
  intro hz
  rw [hz, map_zero] at h
  apply det_traceForm_ne_zero (b.localizationLocalization K (nonZeroDivisors R) L)
  exact h

private theorem pow_dvd_det_of_specialized_kernel {k ι : Type*} [Field k] [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι k[X]) (a : k) (U : Submodule k (ι → k))
    (hU : ∀ v ∈ U, (M.map (eval a)).mulVec v = 0) :
    (X - C a) ^ finrank k U ∣ M.det := by
  classical
  let u := finBasis k U
  let v := U.subtype ∘ u
  have hv : LinearIndependent k v := u.linearIndependent.map' U.subtype U.ker_subtype
  let e := Basis.extend hv.linearIndepOn_id
  let emb (l : Fin (finrank k U)) : hv.linearIndepOn_id.extend (Set.subset_univ _) :=
    ⟨v l, hv.linearIndepOn_id.subset_extend _ (Set.mem_range_self l)⟩
  let _ := FiniteDimensional.fintypeBasisIndex e
  have hcard : Fintype.card _ = Fintype.card ι :=
    (finrank_eq_card_basis e).symm.trans (finrank_eq_card_basis (Pi.basisFun k ι))
  let r := Fintype.equivOfCardEq hcard
  let B := (Pi.basisFun k ι).toMatrix (e.reindex r)
  have hB : IsUnit (B.map C).det := by
    change IsUnit (C.mapMatrix B).det
    rw [← RingHom.map_det, ← Basis.det_apply]
    exact (Basis.isUnit_det _ _).map C
  let d := X - C a
  let L := M * B.map C
  have hd : ∀ i j, j ∈ Set.range (r ∘ emb) → d ∣ L i j := by
    rintro i j ⟨l, rfl⟩
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def]
    change eval₂RingHom (RingHom.id k) a (L i (r (emb l))) = 0
    have hc : e (emb l) = v l := by simp [e, emb]
    simpa [L, B, Matrix.mul_apply, Matrix.mulVec, dotProduct, Basis.toMatrix_apply, hc] using
      congrFun (hU (v l) (u l).property) i
  have hemb : Function.Injective emb := by
    intro x y h
    apply hv.injective
    simpa [e, emb] using congrArg e h
  let s := Finset.univ.map ⟨r ∘ emb, r.injective.comp hemb⟩
  have hs : s.card = finrank k U := by simp [s]
  have hL : d ^ s.card ∣ L.det := by
    rw [Matrix.det_apply']
    apply Finset.dvd_sum
    intro σ _
    apply dvd_mul_of_dvd_right
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun j hj ↦ hd _ _ (by simpa [s] using hj)).trans
      (Finset.prod_dvd_prod_of_subset s Finset.univ _ (Finset.subset_univ s))
  rw [hs, Matrix.det_mul] at hL
  exact (hB.dvd_mul_right).mp hL

private theorem aeval_eq_map {k F : Type*} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F) [Algebra k[X] A] [IsScalarTower k k[X] A]
    {t : F} (hX : (algebraMap k[X] A X : F) = t) (p : k[X]) :
    aeval t p = (algebraMap k[X] A p : F) := by
  let f := A.val.comp (IsScalarTower.toAlgHom k k[X] A)
  change aeval t p = f p
  have he : aeval t = f := Polynomial.algHom_ext (by simpa [f] using hX.symm)
  rw [he]

private theorem trace_aeval {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    {t : F} (ht : Nonconstant k t) (A : Subalgebra k F) [Algebra k[X] A]
    [IsScalarTower k k[X] A] [IsFractionRing A F] [Module.Finite k[X] A] [Module.Free k[X] A]
    (hX : (algebraMap k[X] A X : F) = t) (c : A) :
    aeval t (Algebra.trace k[X] A c) =
      (Algebra.trace k⟮t⟯ F (c : F) : F) := by
  let K := k⟮t⟯
  let tK := IntermediateField.AdjoinSimple.gen k t
  let : Algebra k[X] K := (aeval (R := k) tK).toRingHom.toAlgebra
  let : Algebra k[X] F := ((algebraMap A F).comp (algebraMap k[X] A)).toAlgebra
  have : IsScalarTower k[X] A F := IsScalarTower.of_algebraMap_eq' rfl
  let e := RatFunc.algEquivOfTranscendental t ht.transcendental
  have he : ∀ p : k[X], e (algebraMap k[X] (RatFunc k) p) = algebraMap k[X] K p :=
    RatFunc.algEquivOfTranscendental_algebraMap t ht.transcendental
  let e' : RatFunc k ≃ₐ[k[X]] K := { e.toRingEquiv with commutes' := he }
  have : IsFractionRing k[X] K := IsLocalization.isLocalization_of_algEquiv _ e'
  have htower : IsScalarTower k[X] K F := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change (algebraMap k[X] A p : F) = K.val (aeval tK p)
    rw [← aeval_algHom_apply]
    exact (aeval_eq_map A hX p).symm
  have hh := Algebra.trace_localization (Rₘ := K) (Sₘ := F) k[X] (nonZeroDivisors k[X]) c
  calc
    _ = algebraMap k[X] F (Algebra.trace k[X] A c) := aeval_eq_map A hX _
    _ = algebraMap K F (algebraMap k[X] K (Algebra.trace k[X] A c)) :=
      IsScalarTower.algebraMap_apply k[X] K F _
    _ = _ := congrArg (algebraMap K F) hh.symm

private theorem degree_of_reciprocal_eval {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] {t : F} (ht : Nonconstant k t) (p q : k[X]) (m : ℕ)
    (h : aeval t p * t⁻¹ ^ m = aeval t⁻¹ q) : p.natDegree ≤ m := by
  by_contra! hn
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  let := invertibleOfNonzero ht.ne_zero
  have hrev : aeval t⁻¹ p.reverse * t ^ p.natDegree = aeval t p := by
    simpa only [aeval_def, invOf_eq_inv] using
      eval₂_reverse_mul_pow (algebraMap k F) t p
  have hd : aeval t⁻¹ p.reverse = aeval t⁻¹ (X ^ (p.natDegree - m) * q) := by
    rw [map_mul, map_pow, aeval_X, ← h, ← hrev]
    symm
    calc
      _ = aeval t⁻¹ p.reverse * (t ^ p.natDegree * t⁻¹ ^ (p.natDegree - m + m)) := by
        rw [pow_add]
        ring
      _ = _ := by rw [Nat.sub_add_cancel hn.le, ← mul_pow, mul_inv_cancel₀ ht.ne_zero,
        one_pow, mul_one]
  have heq := (transcendental_iff_injective.mp ht.inv.transcendental) hd
  have hh := congrArg (fun r : k[X] ↦ r.eval 0) heq
  change p.reverse.eval 0 = (X ^ (p.natDegree - m) * q).eval 0 at hh
  rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul, ← coeff_zero_eq_eval_zero,
    coeff_zero_reverse] at hh
  exact (leadingCoeff_ne_zero.mpr hp) hh

private theorem trace_natDegree_le {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] [IsCurve k F] {t : F} (ht : Nonconstant k t)
    (A : Subalgebra k F) [Algebra k[X] A] [IsScalarTower k k[X] A] [IsFractionRing A F]
    [Module.Finite k[X] A] [Module.Free k[X] A] (hX : (algebraMap k[X] A X : F) = t)
    (c : A) (m : ℕ) (hc : ∀ P : Place k F, -(m : ℤ) ≤ P.ord (c : F))
    (hreg : ∀ P : Place k F, P.Reg t → P.Reg (c : F)) :
    (Algebra.trace k[X] A c).natDegree ≤ m := by
  obtain ⟨_, _, _, _, B, _, _, _, _, hB, _, _, _, hY⟩ := FunctionField.chart_full ht.inv
  -- Scaling by the reciprocal parameter makes the function regular on the opposite chart.
  have hmem : (c : F) * t⁻¹ ^ m ∈ B := hB.mem_iff_reg.mpr fun P hP ↦ by
    by_cases hz : (c : F) = 0
    · simp [hz, Place.Reg, P.ord_zero]
    have hle := P.reg_inv_iff.mp hP
    rw [Place.Reg, P.ord_mul hz (pow_ne_zero _ (inv_ne_zero ht.ne_zero)), P.ord_pow, P.ord_inv]
    rcases hle.eq_or_lt with he | hl
    · simpa [he] using hreg P he.ge
    · have hm : (m : ℤ) ≤ m * -P.ord t :=
        le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)
      linarith [hc P]
  let z : B := ⟨_, hmem⟩
  have : Module.IsTorsionFree k[X] B := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    intro p q hpq
    apply transcendental_iff_injective.mp ht.inv.transcendental
    rw [aeval_eq_map B hY, aeval_eq_map B hY, hpq])
  have : Module.Free k[X] B := Module.free_of_finite_type_torsion_free'
  have hKle (x : F) : k⟮x⁻¹⟯ ≤ k⟮x⟯ :=
    IntermediateField.adjoin_simple_le_iff.mpr
      (k⟮x⟯.inv_mem (IntermediateField.mem_adjoin_simple_self k x))
  have hK : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm (hKle t) (by simpa using hKle t⁻¹)
  apply degree_of_reciprocal_eval ht _ (Algebra.trace k[X] B z)
  rw [trace_aeval ht A hX, trace_aeval ht.inv B hY, hK]
  have hscalar : ∃ y : k⟮t⟯, (y : F) = t⁻¹ ^ m :=
    ⟨((IntermediateField.AdjoinSimple.gen k t)⁻¹) ^ m, rfl⟩
  obtain ⟨y, hy⟩ := hscalar
  change (Algebra.trace k⟮t⟯ F (c : F) : F) * t⁻¹ ^ m =
    (Algebra.trace k⟮t⟯ F ((c : F) * t⁻¹ ^ m) : F)
  rw [← hy, mul_comm (c : F)]
  change _ = (Algebra.trace k⟮t⟯ F (algebraMap k⟮t⟯ F y * (c : F)) : F)
  rw [← Algebra.smul_def, map_smul]
  exact mul_comm _ _

/-- The trace discriminant is bounded above by the total twice-weight and accounts for at
least the number of repeated points in each geometric fibre. -/
theorem discriminant_bounds {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsCurve k F] (t : F)
    (hnc : Nonconstant k t) (hs : ∀ P : Place k F, poles (k := k) t P ≤ 1)
    (A : Subalgebra k F) (hA : ∀ f, f ∈ A ↔ ∀ P : Place k F, P.Reg t → P.Reg f)
    [Algebra k[X] A] [IsScalarTower k k[X] A] (hX : ((algebraMap k[X] A .X : A) : F) = t)
    {N : ℕ} (hN : fdeg (k := k) t = N) (b : Module.Basis (Fin N) k[X] A) (w : Fin N → ℕ)
    (hw : ∀ i, (b i : F) ∈ space ((w i) • poles (k := k) t)) :
    let p := Algebra.discr k[X] b
    p ≠ 0 ∧ p.natDegree ≤ 2 * ∑ i, w i ∧
      ∀ a : k, N - Set.ncard {P : Place k F | P.value t = some a} ≤ p.rootMultiplicity a := by
  classical
  subst hN
  let : Module.Finite k[X] A := Module.Finite.of_basis b
  let : Module.Free k[X] A := Module.Free.of_basis b
  obtain ⟨_, _, _, _, B, _, _, hfrac, _, hB, _⟩ := FunctionField.chart_full hnc
  have hAB : A = B := Subalgebra.ext fun f ↦ (hA f).trans hB.mem_iff_reg.symm
  have : IsFractionRing A F := hAB ▸ hfrac
  have hp := discr_ne_zero_of_domain b
  refine ⟨hp, ?_, ?_⟩
  · rw [Algebra.discr_def]
    apply det_natDegree_le _ w
    intro i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    apply trace_natDegree_le hnc A hX _ (w i + w j)
    · intro P
      have bne (l) : (b l : F) ≠ 0 := fun h ↦ b.ne_zero l (Subtype.ext h)
      have weight (l) : -(w l : ℤ) ≤ P.ord (b l : F) := by
        have hl := hw l
        change (b l : F) = 0 ∨ ∀ Q, -((w l • poles t) Q) ≤ Q.ord (b l : F) at hl
        have hpole := (Or.resolve_left hl (bne l)) P
        rw [Finsupp.smul_apply, nsmul_eq_mul, ← neg_mul] at hpole
        have hh := mul_le_mul_of_nonpos_left (hs P) (neg_nonpos.mpr (Int.natCast_nonneg (w l)))
        exact (by simpa only [mul_one] using hh : -(w l : ℤ) ≤ _).trans hpole
      change -(↑(w i + w j) : ℤ) ≤ P.ord ((b i : F) * (b j : F))
      rw [P.ord_mul (bne i) (bne j), Nat.cast_add, neg_add]
      exact add_le_add (weight i) (weight j)
    · intro P hP
      exact (hA _).mp (b i * b j).property P hP
  · intro a
    obtain ⟨U, hdim, hker⟩ := traceFiber_exists_kernel t hnc A hA hX b a
    refine hdim.trans ((le_rootMultiplicity_iff hp).mpr ?_)
    exact pow_dvd_det_of_specialized_kernel (Algebra.traceMatrix k[X] b) a U hker

end AbcDConjecture.LogDet
