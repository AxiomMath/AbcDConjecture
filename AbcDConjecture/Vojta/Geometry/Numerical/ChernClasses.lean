/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Vojta.Statements
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import AbcDConjecture.Transcendence.Geo.Log.Diff
import AbcDConjecture.Transcendence.Geo.Log.Kaehler
import AbcDConjecture.Transcendence.Geo.Log.Ordinary
import AbcDConjecture.Transcendence.Geo.ModSh.Defs
import AbcDConjecture.Transcendence.Geo.ModSh.Top
import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.QC.Projective
import AbcDConjecture.Transcendence.Geo.QC.Scalar
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Vojta.Geometry.Numerical.ChernCocycle
import AbcDConjecture.Vojta.Geometry.Numerical.CurveResidues
import AbcDConjecture.Vojta.Geometry.Numerical.DegreeSpec
import AbcDConjecture.Vojta.Geometry.Numerical.FramedDegree
import AbcDConjecture.Vojta.Geometry.Numerical.LocalResidues
import AbcDConjecture.Vojta.Geometry.Numerical.StalkwiseGluing
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Iso
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Topology.Sober

/-!
# Chern classes and the numerical space

A relation between Chern classes gives a degree relation on every integral closed curve:
restrict the differentials to the curve and sum their residues. In characteristic zero, real
linear independence of the degree functions implies independence of the Chern classes over
the base field. Projective cohomology finiteness then bounds the dimension of the numerical space.
-/

noncomputable section

namespace AbcDConjecture.Vojta.Geometry.NumericalDimension

open _root_.AlgebraicGeometry _root_.CategoryTheory Filter Topology Transcendence
open AbcDConjecture.AlgebraicGeometry (IsProjective Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw atGen regAt_𝒪 𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (comp_spCoord lineMap rawMap spCoord spSections)
open Bridge (sheaf)
open scoped AbcDConjecture.Vojta.Geometry.NumericalDimension.Curve

variable {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)

private lemma scalar (y : Sp k) (a : (Sp k).presheaf.stalk y) : ∃ c : k, Sp.raw c y = a := by
  obtain ⟨s, h, e⟩ := (𝒪 (Sp k)).exists_regAt a
  obtain ⟨c, rfl⟩ := Sp.exists_raw s
    (fun z _ => by rw [Subsingleton.elim z y]; exact (regAt_𝒪 (X := Sp k)).mp h)
  exact ⟨c, e⟩

section Restrict

private def ev (C : NumericalDimension.Curve k) (j : C.C ⟶ X) :
    Raw X →+* C.C.functionField := (atGen C.C).comp (rawMap j)

private def ξ (C : NumericalDimension.Curve k) (j : C.C ⟶ X) : X := j (genericPoint C.C)

private def bar (C : NumericalDimension.Curve k) (j : C.C ⟶ X) :
    X.presheaf.stalk (ξ C j) →+* C.C.functionField := (j.stalkMap (genericPoint C.C)).hom

private lemma ev_scalar (C : NumericalDimension.Curve k) (j : C.C ⟶ X)
    (hj : j ≫ π = C.π) (c : k) : ev C j (spCoord π c) = algebraMap k C.C.functionField c := by
  change atGen C.C (rawMap j (spCoord π c)) = _
  rw [← comp_spCoord, hj, C.atGen_spCoord]

private lemma lift_exists (C : NumericalDimension.Curve k) (j : C.C ⟶ X) (hj : j ≫ π = C.π) :
    ∃ u : cot π (ξ C j) →ₛₗ[bar C j] Ω[C.C.functionField⁄k],
      ∀ a, u ((D π _).dx a) = KaehlerDifferential.D k C.C.functionField (bar C j a) := by
  have h : (Diff.rel (pre π (ξ C j))).IsOrd (bar C j)
      (fun a => KaehlerDifferential.D k C.C.functionField (bar C j a)) := by
    constructor
    · intros; rw [map_add, map_add]
    · intros; rw [map_mul, Derivation.leibniz]
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, rfl⟩ := scalar _ a
      change KaehlerDifferential.D k _ (ev C j (spCoord π c)) = _
      rw [ev_scalar π C j hj, Derivation.map_algebraMap]
    · intro _ _ _ _ h; exact h.elim
  obtain ⟨τ, hτ⟩ := h.rel_lift (strict π _)
  exact ⟨hτ.lift, hτ.lift_dx⟩

private def restrictForm (C : NumericalDimension.Curve k) (j : C.C ⟶ X) (hj : j ≫ π = C.π) :
    (cot π).Raw →+ Ω[C.C.functionField⁄k] where
  toFun w := (lift_exists π C j hj).choose (w (ξ C j))
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

variable (C : NumericalDimension.Curve k) (j : C.C ⟶ X) (hj : j ≫ π = C.π)
include hj

local notation "U" => restrictForm π C j hj

private lemma restrictForm_smul (a : Raw X) (w : (cot π).Raw) : U (a • w) = ev C j a • U w :=
  (lift_exists π C j hj).choose.map_smulₛₗ _ _

private lemma restrictForm_d (a : Raw X) : U (d π a) = KaehlerDifferential.D k _ (ev C j a) :=
  (lift_exists π C j hj).choose_spec _

private lemma restrictForm_scalar (c : k) (w : (cot π).Raw) :
    U (spCoord π c • w) = c • U w := by
  rw [restrictForm_smul, ev_scalar π C j hj, IsScalarTower.algebraMap_smul]

private lemma restrictForm_dl (a : (Raw X)ˣ) : U (dl π a) = C.dlog (ev C j a) := by
  rw [dl, restrictForm_smul, restrictForm_d, NumericalDimension.Curve.dlog]
  congr 1
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, Units.inv_mul, map_one]

variable [IsAlgClosed k]

omit hj in
private lemma ev_reg {y : C.C} {a : Raw X} (ha : (𝒪 X).RegAt (j y) a) :
    ev C j a ∈ Set.range (C.loc y).j :=
  ⟨_, (((regAt_𝒪 (X := X)).mp ha).map j y).toFn⟩

private lemma res_restrictForm (y : C.C) (w : (cot π).Raw) (hw : (cot π).RegAt (j y) w) :
    C.res y (U w) = 0 := by
  have rep (m : cot π (j y)) : ∃ v, (cot π).RegAt (j y) v ∧ v (j y) = m ∧
      ∀ a : Raw X, (𝒪 X).RegAt (j y) a → C.res y (U (a • v)) = 0 := by
    induction m using diff_ind with
    | dx b =>
      obtain ⟨s, h, rfl⟩ := (𝒪 X).exists_regAt b
      refine ⟨d π s, d_reg π h, rfl, fun a ha => ?_⟩
      rw [restrictForm_smul, restrictForm_d]
      exact (C.loc y).res_of_regular (ev_reg C j ha) (ev_reg C j h)
    | add m n hm hn =>
      obtain ⟨s, h, rfl, e⟩ := hm
      obtain ⟨t, g, rfl, f⟩ := hn
      refine ⟨s + t, h.add g, rfl, fun a ha => ?_⟩
      rw [smul_add, map_add, map_add, e a ha, f a ha, add_zero]
    | smul c m hm =>
      obtain ⟨s, h, rfl, e⟩ := hm
      obtain ⟨b, hb, rfl⟩ := (𝒪 X).exists_regAt c
      refine ⟨b • s, hb.smul h, rfl, fun a ha => ?_⟩
      rw [← mul_smul]
      exact e _ (ha.mul hb)
  obtain ⟨v, h, e, hv⟩ := rep (w (j y))
  have sp : ξ C j ⤳ j y := (genericPoint_specializes y).map j.continuous
  have he := (hw.eventuallyEq h e.symm).filter_mono sp
  have huv : U w = U v := congrArg (lift_exists π C j hj).choose he.self_of_nhds
  rw [huv]
  simpa using hv 1 ((𝒪 X).regAt_one _)

private lemma res_ch (L : Line X) (y : C.C) :
    C.res y (U (ch π L (j y))) = - C.weight (lineMap j L) y := by
  rw [ch, restrictForm_dl]
  apply C.weight_frame ((fr_reg L _).pull j y)
  exact ((fr L _).isUnit.map (rawMap j)).map (Pi.evalRingHom _ y)

private theorem relation
    {I : Type*} (L : I → Line X) (t : Finset I) (c : I → k) (w : (cot π).Raw)
    (hw : ∀ x, (cot π).RegAt x ((∑ i ∈ t, spCoord π (c i) • ch π (L i) x) - w)) :
    ∑ i ∈ t, c i * (Vojta.degree (sheaf (lineMap j (L i))) : k) = 0 := by
  let M i := lineMap j (L i)
  have hdeg : ∀ᶠ s : Finset C.C in atTop, ∀ i ∈ t,
      ∑ y ∈ s, C.weight (M i) y = (Vojta.degree (sheaf (M i)) : k) :=
    (eventually_all_finset _).mpr fun i _ => C.weight_degree _ (Numerical.degree_spec C.π _)
  obtain ⟨s, h, e⟩ := (hdeg.and (C.residue (U w))).exists
  calc
    _ = ∑ i ∈ t, ∑ y ∈ s, c i * C.weight (M i) y :=
      Finset.sum_congr rfl fun i hi => by rw [← Finset.mul_sum, h i hi]
    _ = ∑ y ∈ s, - C.res y (U w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have z := res_restrictForm π C j hj y _ (hw (j y))
      simp only [map_sub, sub_eq_zero, map_sum, restrictForm_scalar, map_smul, res_ch,
        smul_neg, Finset.sum_neg_distrib] at z
      rw [← z, neg_neg]
      rfl
    _ = 0 := by rw [Finset.sum_neg_distrib, e, neg_zero]

end Restrict

/-- The degrees of the native realizations of the framed pullbacks on the native test curves. -/
private def degrees (L : Line X) (Z : Vojta.Curve X) : ℝ :=
  Vojta.degree (sheaf (lineMap Z.i L))

private lemma range_degrees :
    Set.range (degrees (X := X)) = Vojta.numClass '' {F : X.Modules | Vojta.IsLine F} := by
  have hclass (L : Line X) : degrees L = Vojta.numClass (sheaf L) :=
    funext fun Z => (Numerical.numClass_sheaf_apply L Z).symm
  ext v
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨sheaf L, (Line.exists_iff _).mp ⟨L, ⟨Iso.refl _⟩⟩, (hclass L).symm⟩
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨L, ⟨e⟩⟩ := (Line.exists_iff F).mpr hF
    exact ⟨L, (hclass L).trans (Comparison.numClass_iso e)⟩

/-- The real numerical space of a projective scheme over an algebraically closed field of
characteristic zero is finite-dimensional. -/
public theorem finite_numericalSpace [IsAlgClosed k] [CharZero k] [IsProjective π] :
    FiniteDimensional ℝ (Vojta.numericalSpace X) := by
  obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent ℝ (Set.range (degrees (X := X)))
  choose L hL using fun i : b => sub i.property
  suffices Finite b by
    rw [Vojta.numericalSpace, ← range_degrees, ← sp]
    exact FiniteDimensional.span_of_finite _ (Set.toFinite b)
  let := (cot π).scalar (spSections π)
  refine finite_of_independent (cot π) (spSections π)
    ((QC.finite_projective π (fp π)).finite 1) (fun i => ch π (L i)) (fun i => ch_coh π _) ?_
  intro t c w hw i hi
  -- Degrees are integers, so every rational linear functional preserves the degree relation.
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun f => ?_
  suffices (f (c i) : ℝ) = 0 by exact_mod_cast this
  refine linearIndependent_iff'.mp li t (fun j => (f (c j) : ℝ)) ?_ i hi
  funext Z
  rw [Finset.sum_apply]
  simp only [← hL, Pi.smul_apply, degrees, smul_eq_mul, Pi.zero_apply]
  let d j := Vojta.degree (sheaf (lineMap Z.i (L j)))
  let := Z.integral
  let := Z.closed
  have := IsProjective.of_isClosedImmersion Z.i
  let C : NumericalDimension.Curve k := { C := Z.C, π := Z.i ≫ π, dim := Z.dim }
  have h : ∑ j ∈ t, c j * (d j : k) = 0 := relation π C Z.i rfl L t c w hw
  have q : ∑ j ∈ t, f (c j) * (d j : ℚ) = 0 := by
    rw [← map_zero f, ← h, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, mul_comm (c j), ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  exact_mod_cast q

end AbcDConjecture.Vojta.Geometry.NumericalDimension
