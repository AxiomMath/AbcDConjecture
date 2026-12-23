/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Numerical.FramedDegree
public import AbcDConjecture.Vojta.Geometry.Numerical.LocalResidues
public import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Transcendence.Geo.QC.LineDuality
import AbcDConjecture.Transcendence.Geo.QC.Projective
import AbcDConjecture.Transcendence.Geo.QC.Scalar
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Numerical.CurveCutLengths
import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions
import AbcDConjecture.Vojta.Geometry.Numerical.StalkwiseGluing
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Residues and degrees on projective curves

The diagonal map to principal parts is Fredholm by projective finiteness and the gluing
obstruction in first cohomology. This gives the residue theorem on the curve and identifies
the sum of logarithmic residues of frame coefficients with the degree of a line bundle.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.NumericalDimension.Curve

open _root_.AlgebraicGeometry CategoryTheory Filter Topology Transcendence
open AbcDConjecture
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (spCoord spSections)
open LineBundle Numerical
open scoped ENat

variable {k : Type} [Field k] (X : Curve k)
variable [IsAlgClosed k]

local notation "O" => (1 : X.C.Line)

/-- The kernel of the diagonal map consists of global regular functions, hence is finite. -/
theorem ker : FiniteDimensional k (LinearMap.ker X.diag) := by
  let g : S X.π (O).toMod →ₗ[k] X.C.functionField := {
    toFun := fun (s : (O).toMod.Sections) => s _ ()
    map_add' := by intros; rfl
    map_smul' := by
      intro c s
      change (O).toMod.Sections at s
      let a : X.C.Raw := fun x => s x ()
      change X.C.atGen (X.π.spCoord c * a) = c • X.C.atGen a
      rw [map_mul, X.atGen_spCoord, Algebra.smul_def]
  }
  have := finite_S X.π (O).fp
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range g) ?_
  intro a ha
  obtain ⟨s, hs, e⟩ : ∃ s, (O).Reg s ∧ X.C.atGen s = a := by
    rw [← regular_everywhere_iff]
    intro x
    rw [X.reg, ← Local.q_zero]
    change proj X.loc x (X.diag a) = _
    rw [LinearMap.mem_ker.mp ha, map_zero]
  exact ⟨(O).sectionOfReg s hs, e⟩

private def val (p : Parts X.loc) (x : X.C) : X.C.Raw :=
  (O).extendFn ((X.loc x).lift (proj X.loc x p))

private theorem val_coh (p : Parts X.loc) (x : X.C) :
    ∀ᶠ y in 𝓝 x, (O).RegAt y (X.val p x - X.val p y) := by
  let a y := (X.loc y).lift (proj X.loc y p)
  have h : ∀ᶠ y in cofinite, (O).Regular y (a x) ∧ (O).Regular y (a y) := by
    filter_upwards [X.cof (a x), proj_finite _ p] with y h e
    rw [X.reg, X.reg]
    refine ⟨h, 0, ?_⟩
    dsimp [a]; rw [e, map_zero, map_zero]
  filter_upwards [X.near _ h ⟨regular_genericPoint .., regular_genericPoint ..⟩ x] with y hy
  by_cases e : x = y
  · rw [e, sub_self]; exact (O).regAt_zero _
  · exact (hy e).1.regAt_extendFn.sub (hy e).2.regAt_extendFn

/-- Principal parts modulo global rational functions form a finite-dimensional space. -/
theorem coker : FiniteDimensional k (Parts X.loc ⧸ LinearMap.range X.diag) := by
  let W := LinearMap.range X.diag
  let I := Module.Free.ChooseBasisIndex k (Parts X.loc ⧸ W)
  let b : Module.Basis I k _ := Module.Free.chooseBasis k (Parts X.loc ⧸ W)
  choose p hp using fun i => W.mkQ_surjective (b i)
  suffices Finite I from Module.Finite.of_basis b
  refine finite_of_independent (O).toMod X.π.spSections
    (by let := (O).toMod.scalar X.π.spSections; exact (QC.finite_projective X.π (O).fp).finite 1)
    (fun i => X.val (p i)) (fun i => X.val_coh (p i)) ?_
  intro t c w hw
  refine linearIndependent_iff'.mp b.linearIndependent t c ?_
  have he : ∑ i ∈ t, c i • p i ∈ W := by
    refine ⟨X.C.atGen w, ?_⟩
    symm; apply parts_ext; intro x
    have h : (O).RegAt x
        ((∑ i ∈ t, X.π.spCoord (c i) * X.val (p i) x) - (show X.C.Raw from w)) := hw x
    have z := h.regular
    rw [X.reg, ← Local.q_zero, map_sub, map_sub, sub_eq_zero, map_sum, map_sum] at z
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
    rw [map_smul, map_mul, X.atGen_spCoord, val, atGen_extendFn, ← Algebra.smul_def,
      map_smul, Local.lift_spec]
  simpa only [map_sum, map_smul, hp] using
    (show W.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero W).mpr he)

/-- Rational differentials over the ground field. -/
abbrev Forms := Ω[X.C.functionField⁄k]

/-- The local trace residue of a rational differential. -/
def res (x : X.C) : X.Forms →ₗ[k] k := (X.loc x).res

/-- The sum of the residues of a rational differential is zero. -/
theorem residue (ω : X.Forms) :
    ∀ᶠ s : Finset X.C in atTop, ∑ x ∈ s, X.res x ω = 0 := by
  have : FiniteDimensional k (LinearMap.ker (pp X.loc X.cof)) := X.ker
  have : FiniteDimensional k (Parts X.loc ⧸ LinearMap.range (pp X.loc X.cof)) := X.coker
  exact residue_theorem X.loc X.cof ω

/-- The logarithmic differential of a rational function. -/
def dlog (a : X.C.functionField) : X.Forms := a⁻¹ • KaehlerDifferential.D k X.C.functionField a

omit [IsAlgClosed k] in
theorem dlog_mul {a b : X.C.functionField} (ha : a ≠ 0) (hb : b ≠ 0) :
    X.dlog (a * b) = X.dlog a + X.dlog b := by
  unfold dlog
  rw [Derivation.leibniz, smul_add, ← mul_smul, ← mul_smul, mul_inv_rev,
    inv_mul_cancel_right₀ ha, mul_comm b⁻¹, inv_mul_cancel_right₀ hb, add_comm]

/-- The local contribution to the degree, given by the residue of the logarithmic
 differential of the change-of-frame coefficient. -/
def weight (L : X.C.Line) (x : X.C) : k := X.res x (X.dlog (L.coeff x))

/-- Using a regular section instead of the generic frame adds the residue of its generic value. -/
theorem weight_reg {L : X.C.Line} {x : X.C} {s : X.C.Raw}
    (hs : L.RegAt x s) (hx : s x ≠ 0) :
    X.weight L x + X.res x (X.dlog (X.C.atGen s)) = (vanishing s x).toNat := by
  have hn := (map_ne_zero_iff _ (X.C.toFn_injective x)).mpr hx
  rw [hs.toFn] at hn
  have := X.fin x _ hx
  rw [weight, ← map_add,
    ← X.dlog_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    ← hs.toFn, vanishing, ← X.length_eq x _ hx, Module.length_eq_finrank,
    ENat.toNat_natCast]
  exact (X.loc x).res_dlog _ hx

/-- A local frame has no vanishing contribution. -/
theorem weight_frame {L : X.C.Line} {x : X.C} {s : X.C.Raw}
    (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    X.res x (X.dlog (X.C.atGen s)) = - X.weight L x := by
  rw [eq_neg_iff_add_eq_zero, add_comm, X.weight_reg hs hu.ne_zero,
    (vanishing_eq_zero x).mpr hu, ENat.toNat_zero, Nat.cast_zero]

private theorem weight_eff {L : X.C.Line} {s : X.C.Raw}
    (hs : L.Reg s) (hn : s ≠ 0) :
    ∀ᶠ t : Finset X.C in atTop, ∑ x ∈ t, X.weight L x = Numerical.zeros s := by
  have f := (finiteZeros X.π X.dim.le hs hn).finite
  filter_upwards [eventually_ge_atTop f.toFinset, X.residue (X.dlog (X.C.atGen s))]
    with t ht e
  rw [Numerical.zeros, finsum_eq_sum_of_support_subset _ (s := t), Nat.cast_sum,
    ← add_zero (∑ x ∈ t, X.weight L x), ← e, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun x _ => X.weight_reg (hs x) ((reg_ne_zero_iff hs x).mp hn)
  · exact fun x hx => ht (f.mem_toFinset.mpr (support_toNat hx))

/-- Summing logarithmic residues of frame coefficients gives the native line bundle degree. -/
theorem weight_degree (L : X.C.Line) {d : ℤ} (hd : Vojta.IsDegree (Bridge.sheaf L) d) :
    ∀ᶠ t : Finset X.C in atTop, ∑ x ∈ t, X.weight L x = d := by
  obtain ⟨M, s, v, hs, hns, hv, hnv, rfl⟩ := (isDegree_iff_framed L d).mp hd
  filter_upwards [X.weight_eff hs hns, X.weight_eff hv hnv] with t es ev
  push_cast
  rw [← es, ← ev, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [weight, weight, weight, coeff_mul,
    X.dlog_mul (coeff_ne_zero L x) (coeff_ne_zero M x), map_add]

end AbcDConjecture.Vojta.Geometry.NumericalDimension.Curve
