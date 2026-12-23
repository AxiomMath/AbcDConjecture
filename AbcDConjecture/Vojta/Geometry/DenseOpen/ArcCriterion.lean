/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Arc.LogCanonicalTensors
public import AbcDConjecture.Vojta.Geometry.DenseOpen.ArcTransfer
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.AmplePowers
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Proj.Tautological
import AbcDConjecture.Vojta.Geometry.Birational.PoleCriterion
import AbcDConjecture.Vojta.Geometry.DenseOpen.TangentBasis
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalSections
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionFieldExtension
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The arc criterion on simple normal crossings pairs

In `ArcGoal`, `H` is big, `K` is log canonical, and the boundary section `σ` is locally the product
of the marked étale coordinates `z` up to a unit. In the generic trivialization with generator `c`,
the determinant of the local dlog frame `e` in the basis `b` is a regular local generator. The
polynomial `P` is on copies of the tangent space with coordinates dual to `b`; the twist by
`H^(-N)` has denominator `(H.coeff y)^N` in the local regularity test.

* `Place Y` indexes the valuation rings of the function field over the base; the good places
  include the codimension-one valuations.
* The ratios of the homogeneous coordinates in `coords` include field generators. A subfamily cuts
  out the boundary, and the ratio of pivot coordinates agrees with the local boundary product up to
  a unit (`eqn`).
* Polarization (`Polar`) preserves the tensor bound. The dlog dual frame acts integrally on the
  valuation rings at good places by étaleness.
* If `D = b.det e` is the local determinant, the tangent frame has determinant `D⁻¹`. For a
  positive power `m` and scalar `C`, integrality of `(D^(-a) / H.coeff)^m * C` at the good places
  gives a regular section `(c^a)^m * C` of `(K^a / H)^m` by Hartogs.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory AbcDConjecture
open AbcDConjecture.AlgebraicGeometry (IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw atGen fnLocal toFn_inv_mem toFn_mem)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (spFn_mem)
open AbcDConjecture.Transcendence.LineBundle

namespace AbcDConjecture.Vojta.Geometry.DenseOpen.ArcBridge

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y]
variable (π : Y ⟶ Spec (.of k))

/-- Include valuation rings with center, in a form that also includes an
explicit place for each codimension-one stalk. -/
structure Place (Y : Scheme.{0}) [IsIntegral Y] where
  y : Y
  O : ValuationSubring Y.functionField
  includesLocal : Y.fnLocal y ≤ O.toSubring

/-- A good place is one whose valuation ring is exactly the image of the stalk at its center. -/
def Good (v : Place Y) : Prop := Y.fnLocal v.y = v.O.toSubring

lemma mem_of_good {v : Place Y} (h : Good v) (x : Y.functionField) :
    x ∈ v.O ↔ x ∈ Y.fnLocal v.y := by rw [h]; rfl

lemma valuation_place (y : Y) [ValuationRing (Y.presheaf.stalk y)] :
    ∃ v : Place Y, Good v ∧ y = v.y :=
  ⟨⟨y, ⟨Y.fnLocal y, ValuationRing.isInteger_or_isInteger (Y.presheaf.stalk y)⟩, le_rfl⟩,
    rfl, rfl⟩

lemma cover_places [IsProper π] (O : ValuationSubring Y.functionField) (h : ∀ a, spFn π a ∈ O) :
    ∃ v : Place Y, v.O = O := by
  obtain ⟨z, hz⟩ := extends_ptFn π O h
  let y := z (IsLocalRing.closedPoint O)
  let f := Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes (Set.mem_univ y))
  have heq :
      Scheme.stalkClosedPointTo z ≫ CommRingCat.ofHom (algebraMap O Y.functionField) = f := by
    apply Spec.map_injective
    apply (cancel_mono (Y.fromSpecStalk y)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hz]
    exact (Scheme.SpecMap_stalkSpecializes_fromSpecStalk _).symm
  refine ⟨⟨y, O, ?_⟩, rfl⟩
  rintro _ ⟨a, rfl⟩
  have ha := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) a
  exact ha ▸ (Scheme.stalkClosedPointTo z a).property

lemma big_local [CompactSpace Y] [QuasiSeparatedSpace Y] {H : Y.Line}
    (h : Big H) {A : Set Y.functionField} (hA : A.Finite) :
    ∃ (n : ℕ) (c : Y.functionField), 0 < n ∧ c ≠ 0 ∧ ∀ v : Place Y,
      H.coeff v.y ^ n * c ∈ v.O ∧ ∀ f ∈ A, H.coeff v.y ^ n * c * f ∈ v.O := by
  obtain ⟨n, ⟨s, hs, hne, ht⟩, hn⟩ :=
    ((h.eventually_ratios 1 hA).and (Filter.eventually_gt_atTop 0)).exists
  rw [mul_one] at hs ht
  refine ⟨n, Y.atGen s, hn, hne, fun v => ?_⟩
  rw [← coeff_pow]
  refine ⟨v.includesLocal (hs v.y).regular, fun f hf => ?_⟩
  obtain ⟨t, ht, he⟩ := ht f hf
  rw [mul_assoc, mul_comm (Y.atGen s), ← he]
  exact v.includesLocal (ht v.y).regular

lemma ratio_eq {L : Y.Line} {s t : Y.Raw} {y : Y} (hs : L.RegAt y s) (ht : L.RegAt y t) :
    Y.atGen s / Y.atGen t =
      algebraMap (Y.presheaf.stalk y) Y.functionField (s y) /
        algebraMap (Y.presheaf.stalk y) Y.functionField (t y) := by
  rw [hs.toFn, ht.toFn, mul_div_mul_left _ _ (L.coeff_ne_zero y)]

lemma ratio_mem {L : Y.Line} {s t : Y.Raw} {y : Y} (hs : L.RegAt y s) (ht : L.RegAt y t)
    (hu : IsUnit (t y)) : Y.atGen s / Y.atGen t ∈ Y.fnLocal y := by
  rw [ratio_eq hs ht, div_eq_mul_inv]
  exact mul_mem (Y.toFn_mem ..) (Y.toFn_inv_mem hu)

lemma coords [IsProjective π] {B : Y.Line} {σ : Y.Raw}
    (hσ : B.Reg σ) (hne : Y.atGen σ ≠ 0) :
    letI := (spFn π).toAlgebra
    ∃ (ι : Type) (_ : Finite ι) (x : ι → Y.functionField) (i₀ : ι) (D : Set ι) (p q : Y → ι),
      x i₀ = 1 ∧ IntermediateField.adjoin k (Set.range x) = ⊤ ∧
      (∀ y, x (p y) ≠ 0) ∧ (∀ y i, x i / x (p y) ∈ Y.fnLocal y) ∧
      (∀ y, q y ∈ D) ∧ (∀ y, x (q y) ≠ 0) ∧
      (∀ y, ∀ i ∈ D, x i / x (q y) ∈ Y.fnLocal y) ∧
      (∀ y, ∃ u : (Y.presheaf.stalk y)ˣ, x (q y) / x (p y) =
        algebraMap (Y.presheaf.stalk y) Y.functionField (σ y * u.val)) := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let := (spFn π).toAlgebra
  have := essFiniteType_spFn π
  obtain ⟨S, hS⟩ : (⊤ : IntermediateField k Y.functionField).FG := IntermediateField.fg_top ..
  obtain ⟨L, ha⟩ := IsProjective.exists_isAmple π
  obtain ⟨n, ⟨ha₁, ha₂⟩, s₀, hs₀, h₀, hs⟩ :=
    ((ha.eventually_globallyGenerated.and (ha.eventually_globallyGenerated_mul B⁻¹)).and
      (ha.big.eventually_ratios 1 S.finite_toSet)).exists
  rw [mul_one] at hs₀ hs
  choose s hs es using fun f : ↥S => hs f.val f.property
  obtain ⟨I, _, a, ha⟩ := ha₁.exists_generates
  obtain ⟨J, _, b, hb⟩ := ha₂.exists_generates
  choose p hp using ha.exists_isUnit
  choose q hq using hb.exists_isUnit
  let ι := Option (↥S ⊕ (I ⊕ J))
  let l : I → ι := fun i => some (.inr (.inl i))
  let r : J → ι := fun j => some (.inr (.inr j))
  let v : ι → Y.Raw := fun i => i.elim s₀ (Sum.elim s (Sum.elim a (fun j => b j * σ)))
  have hv : ∀ i, (L ^ n).Reg (v i) := by
    rintro (_ | (f | (i | j)))
    · exact hs₀
    · exact hs f
    · exact ha.reg i
    · change (L ^ n).Reg (b j * σ)
      simpa using (hb.reg j).mul hσ
  let x := fun i => Y.atGen (v i) / Y.atGen s₀
  have ex (i j) : x i / x j = Y.atGen (v i) / Y.atGen (v j) :=
    div_div_div_cancel_right₀ h₀ _ _
  refine ⟨ι, inferInstance, x, none, Set.range r, fun y => l (p y), fun y => r (q y),
    div_self h₀, ?_, ?_, ?_, fun _ => Set.mem_range_self _, ?_, ?_, ?_⟩
  · apply top_unique
    rw [← hS]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    intro f hf
    refine ⟨some (.inl ⟨f, hf⟩), ?_⟩
    exact (div_eq_iff h₀).mpr (es ⟨f, hf⟩)
  · exact fun y => div_ne_zero ((ha.reg _ y).atGen_ne_zero (hp y)) h₀
  · intro y i
    rw [ex]
    exact ratio_mem (hv i y) (hv _ y) (hp y)
  · intro y
    apply div_ne_zero _ h₀
    change Y.atGen (b _ * σ) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ((hb.reg _ y).atGen_ne_zero (hq y)) hne
  · rintro y _ ⟨j, rfl⟩
    rw [ex]
    change Y.atGen (b j * σ) / Y.atGen (b (q y) * σ) ∈ _
    rw [map_mul, map_mul, mul_div_mul_right _ _ hne]
    exact ratio_mem (hb.reg j y) (hb.reg _ y) (hq y)
  · intro y
    refine ⟨(hq y).unit * (hp y).unit⁻¹, ?_⟩
    rw [ex, ratio_eq (hv _ y) (hv _ y)]
    let ιy := algebraMap (Y.presheaf.stalk y) Y.functionField
    change ιy (b (q y) y * σ y) / ιy (a (p y) y) = _
    rw [div_eq_iff ((hp y).map ιy).ne_zero, ← map_mul]
    congr 1
    rw [Units.val_mul, mul_assoc, mul_assoc,
      show (↑(hp y).unit⁻¹ : Y.presheaf.stalk y) * a (p y) y = 1
      from (hp y).unit.inv_mul, mul_one]
    exact mul_comm _ _

lemma conclude [Smooth π] (K H : Y.Line) (a : ℕ) (c : Y.functionField) (hc : c ≠ 0)
    (D : Y → Y.functionField) (hn : ∀ y, D y ≠ 0) (hD : ∀ y, K.Regular y (c * D y))
    (h : ∃ (m : ℕ) (C : Y.functionField), 0 < m ∧ C ≠ 0 ∧ ∀ v : Place Y, Good v →
      ((D v.y)⁻¹ ^ a / H.coeff v.y) ^ m * C ∈ v.O) :
    QEff (K ^ a / H) := by
  obtain ⟨m, C, hm, hC, h⟩ := h
  refine ⟨m, hm, (eff_iff_dvr π).mpr
    ⟨(c ^ a) ^ m * C, mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hC, ?_⟩⟩
  intro y _
  obtain ⟨v, hv, rfl⟩ := valuation_place y
  have hy := mul_mem (pow_mem (pow_mem (hD v.y) a) m) ((mem_of_good hv _).mp (h v hv))
  rw [← mul_assoc, ← mul_pow, ← mul_div_assoc, ← mul_pow, mul_assoc, mul_assoc,
    mul_inv_cancel₀ (hn v.y), mul_one, mul_pow, mul_div_right_comm, mul_pow, mul_assoc] at hy
  rw [Regular, coeff_pow, coeff_div, coeff_pow]
  exact hy

lemma inv_coord (v : Place Y) {n : ℕ} (z : Fin n → Y.presheaf.stalk v.y) {p q : Y.functionField}
    (e : ∃ u : (Y.presheaf.stalk v.y)ˣ, q / p =
      algebraMap (Y.presheaf.stalk v.y) Y.functionField ((∏ j, z j) * u.val))
    (hp : p ≠ 0) (hq : q ≠ 0) (i : Fin n) (h : p / q ∈ v.O) :
    (algebraMap (Y.presheaf.stalk v.y) Y.functionField (z i))⁻¹ ∈ v.O := by
  obtain ⟨u, e⟩ := e
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, map_mul] at e
  rw [inv_eq_of_mul_eq_one_right (show algebraMap (Y.presheaf.stalk v.y) Y.functionField (z i) *
      (_ * (p / q)) = 1 by
      rw [← mul_assoc, ← e, ← inv_div, inv_mul_cancel₀ (div_ne_zero hp hq)])]
  exact mul_mem (v.includesLocal (Y.toFn_mem ..)) h

/-- The function-field arc estimate implies the geometric arc criterion. -/
public theorem _root_.AbcDConjecture.Vojta.Geometry.DenseOpen.arc (arc : Arc.Claim) : ArcGoal := by
  intro k _ _ Y _ π _ _ K B H σ hσ hH
  let := (spFn π).toAlgebra
  intro n b c hc Slots _ P N a hP hdeg h
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have := charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
  choose z e het hz hass he hdet hcost using h
  have preserves (y : Y) (i : Fin n) (f : Y.functionField) (hf : f ∈ Y.fnLocal y) :
      Tangent.dual (e y) i f ∈ Y.fnLocal y := by
    let := (spOs π y).toAlgebra
    have : IsScalarTower k (Y.presheaf.stalk y) Y.functionField :=
      .of_algebraMap_eq fun t => (toFn_spOs π y t).symm
    exact Tangent.dual_preserves (e := e y) (het y) (he y) i f hf
  have hne : Y.atGen σ ≠ 0 :=
    (hass (genericPoint Y)).ne_zero_iff.mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => hz _ i)
  obtain ⟨ι, _, x, i₀, D, p, q, h₀, hgen, hp, hxp, hqD, hq, hxq, hpq⟩ := coords π hσ hne
  have eqn (y : Y) : ∃ u : (Y.presheaf.stalk y)ˣ,
      x (q y) / x (p y) =
        algebraMap (Y.presheaf.stalk y) Y.functionField ((∏ i, z y i) * u.val) := by
    obtain ⟨u, hu⟩ := hpq y
    obtain ⟨w, hw⟩ := (hass y).symm
    exact ⟨w * u, by rw [Units.val_mul, ← mul_assoc, hw, ← hu]⟩
  obtain ⟨d, hd, t, ht, hcost'⟩ := Tangent.exists_tensor b hP
  let S : Arc.Data k Y.functionField ι (Place Y) :=
    { x := x, one := i₀, x_one := h₀, gen := hgen, B := D
      good := Good, O := Place.O
      base_mem := fun v a => v.includesLocal (spFn_mem π _ a)
      cover := cover_places π
      p := fun v => p v.y
      xp_ne := fun v => hp v.y
      xp_pivot := fun v i => v.includesLocal (hxp _ i)
      q := fun v => q v.y
      q_mem := fun v => hqD v.y
      xq_ne := fun v => hq v.y
      xq_pivot := fun v i hi => v.includesLocal (hxq _ i hi)
      r := n
      e := fun v => Tangent.dual (e v.y)
      y := fun v i => algebraMap (Y.presheaf.stalk v.y) Y.functionField (z v.y i)
      y_ne := fun v i => (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hz _ i)
      y_mem := fun v _ => v.includesLocal (Y.toFn_mem ..)
      y_inv_mem := fun v => inv_coord v _ (eqn _) (hp _) (hq _)
      dlog_y := fun v => Tangent.dual_log (he v.y)
      good_mem := fun v hv i f hf =>
        v.includesLocal (preserves v.y i f ((mem_of_good hv _).mp hf))
      good_boundary := by
        intro v _ i
        obtain ⟨u, hu⟩ := eqn v.y
        rw [hu, map_mul, map_prod]
        exact v.includesLocal (Tangent.dual_log_prod (he v.y) _ i (preserves _ i)
          (Y.toFn_mem ..) (Y.toFn_inv_mem u.isUnit))
      h := fun v => H.coeff v.y
      h_ne := fun _ => H.coeff_ne_zero _
      big := big_local hH
      d := d, t := t, t_ne := ht, N := N
      t_cost := fun v i => v.includesLocal (hcost' (e v.y) _ _ (hcost v.y) i) }
  rw [Nat.mul_comm] at hdeg
  obtain ⟨m, C, hm, hC, r⟩ := arc S a (hd.trans_lt hdeg) (Tangent.dual b)
  refine conclude π _ _ _ c hc (fun y => b.det (e y))
    (fun y => (b.isUnit_det _).ne_zero) ?_ ⟨m, C, hm, hC, ?_⟩
  · intro y
    obtain ⟨s, hs, _, heq⟩ := hdet y
    rw [← heq]
    exact hs.regular
  · intro v hv
    rw [← Tangent.dual_det]
    exact r v hv

end AbcDConjecture.Vojta.Geometry.DenseOpen.ArcBridge
