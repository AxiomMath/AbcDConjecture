/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.BinaryForms
public import AbcDConjecture.Identities.PowerSumSpan
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Sober
import AbcDConjecture.Geometry.Coordinate
import AbcDConjecture.Geometry.Threshold.BinaryMarks
import AbcDConjecture.Geometry.Threshold.BinaryScaledProj
import AbcDConjecture.Geometry.Threshold.BinarySchemeImage
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Identities.PowerSumImage
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.StructureSheaf
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-! # The function field of the binary parametrization -/

open AlgebraicGeometry CategoryTheory MvPolynomial Limits

namespace AbcDConjecture.Threshold.BinaryCurve

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

section FunctionField

private theorem field_surj_of_power_ratios {K R F E : Type} [Field K] [CharZero K]
    [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F] [Field E]
    (e : Polynomial K ≃+* R) (φ : E →+* F) {a : ℕ} (ha : 0 < a)
    (hC : ∀ c, algebraMap R F (e (Polynomial.C c)) ∈ φ.fieldRange)
    (hX : (algebraMap R F (e Polynomial.X)) ^ a ∈ φ.fieldRange)
    (h1X : (1 + algebraMap R F (e Polynomial.X)) ^ a ∈ φ.fieldRange) :
    Function.Surjective φ := by
  let f := (algebraMap R F).comp e.toRingHom
  let : Algebra K F := (f.comp Polynomial.C).toAlgebra
  let u := f Polynomial.X
  let L : IntermediateField K F := { φ.fieldRange with algebraMap_mem' := hC }
  have hf : (Polynomial.aeval u).toRingHom = f := by
    apply Polynomial.ringHom_ext
    · intro c
      exact Polynomial.aeval_C u c
    · exact Polynomial.aeval_X u
  have hu : Transcendental K u := by
    apply transcendental_iff_injective.mpr
    change Function.Injective (Polynomial.aeval u).toRingHom
    rw [hf]
    exact (IsFractionRing.injective R F).comp e.injective
  have hle : IntermediateField.adjoin K {u ^ a, (1 + u) ^ a} ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases hx with hx | hx
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hX
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ h1X
  have huL : u ∈ L := hle (mem_adjoin_translated_powers u hu a a ha ha)
  have heL : ∀ x : R, algebraMap R F x ∈ L := by
    intro x
    obtain ⟨p, rfl⟩ := e.surjective x
    change f p ∈ L
    rw [← hf]
    change Polynomial.aeval u p ∈ L
    rw [IntermediateField.aeval_coe L (⟨u, huL⟩ : L)]
    exact Subtype.property _
  intro x
  obtain ⟨m, d, _, rfl⟩ := IsFractionRing.div_surjective R x
  exact L.div_mem (heL m) (heL d)

/-- A dominant separated morphism of locally finite type between integral schemes is
birational if its map on generic stalks is an isomorphism. -/
public theorem birat_of_generic_stalk_iso {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] [IsSeparated f] [LocallyOfFiniteType f]
    (h : IsIso (f.stalkMap (genericPoint X))) : Vojta.Birat f := by
  let := h
  let x := genericPoint X
  let y := f x
  let g := Spec.map (inv (f.stalkMap x)) ≫ X.fromSpecStalk x
  have hg : g ≫ f = Y.fromSpecStalk y ≫ 𝟙 Y := by
    dsimp only [g]
    rw [Category.comp_id]
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  obtain ⟨U, hyU, j, hj, hj'⟩ := spread_out_of_isGermInjective' (𝟙 Y) f g hg
  rw [Category.comp_id] at hj'
  have hjdom : IsDominant j := by
    apply IsDominant.mk
    have hpoint : x ∈ Set.range j := by
      refine ⟨U.fromSpecStalkOfMem y hyU (IsLocalRing.closedPoint _), ?_⟩
      change (U.fromSpecStalkOfMem y hyU ≫ j) (IsLocalRing.closedPoint _) = x
      rw [← hj]
      have : IsLocalHom (inv (f.stalkMap x)).hom := isLocalHom_of_isIso _
      rw [show g (IsLocalRing.closedPoint _) = x from by
        change X.fromSpecStalk x (Spec.map (inv (f.stalkMap x)) (IsLocalRing.closedPoint _)) = x
        rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]]
    exact (show Dense {x} from fun z => (genericPoint_spec X).symm ▸ Set.mem_univ z).mono
      (Set.singleton_subset_iff.mpr hpoint)
  have hidom : IsDominant U.ι := by
    rw [← hj']
    infer_instance
  let V := pullback f U.ι
  let s := pullback.lift j (𝟙 U.toScheme) (by simpa using hj')
  have hs₁ : s ≫ pullback.fst f U.ι = j := pullback.lift_fst _ _ _
  have hs₂ : s ≫ pullback.snd f U.ι = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsClosedImmersion (s ≫ pullback.snd f U.ι) := hs₂.symm ▸ inferInstance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s (pullback.snd f U.ι)
  have : IsOpenImmersion (pullback.fst f U.ι) := inferInstance
  have : IsDominant (s ≫ pullback.fst f U.ι) := hs₁.symm ▸ hjdom
  have : IsDominant s := IsDominant.of_comp_of_isOpenImmersion s (pullback.fst f U.ι)
  have : IsReduced V := isReduced_of_isOpenImmersion (pullback.fst f U.ι)
  have : IsSchemeTheoreticallyDominant s := .of_isDominant s
  have : IsIso s := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr s.ker_eq_bot
  have : IsOpenImmersion j := hs₁ ▸ inferInstance
  exact ⟨_, j, inferInstance, hjdom, hj' ▸ inferInstanceAs (IsOpenImmersion U.ι),
    hj' ▸ hidom⟩

open HomogeneousLocalization
open scoped BigOperators

variable {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) {γ : ℕ → ℤ}
variable (hγ : ∀ i ≤ n - 2, γ i ≠ 0) (hsum : ∑ j, browkinBrzezinskiForms n γ j = 0)

local notation "P" => Proj (homogeneousSubmodule (Fin 2) K)
local notation "B" => homogeneousSubmodule (Fin 2) K
local notation "A" => homogeneousSubmodule (Fin n) K
local notation "a" => (2 * n - 3)

omit [CharZero K] in
private theorem bbGeneric_spec : IsGenericPoint (bbGeneric (K := K) : P) Set.univ := by
  change closure ({bbGeneric (K := K)} : Set (ProjectiveSpectrum B)) = Set.univ
  exact Set.eq_univ_iff_forall.mpr fun y =>
    (ProjectiveSpectrum.le_iff_mem_closure B _ y).mp
      (show (⊥ : HomogeneousIdeal B) ≤ y.asHomogeneousIdeal from bot_le)

/-- The binary parametrization induces an isomorphism of generic stalks onto its image.
The pulled-back coordinate ratios generate the rational function field of the line. -/
public theorem bbMap_generates_stalk [IsIntegral P] :
    let g := bbMap K n hn γ hγ hsum
    IsIso (g.toImage.stalkMap (genericPoint P)) := by
  classical
  let p := genericPoint P
  let g := bbMap K n hn γ hγ hsum
  change IsIso (g.toImage.stalkMap p)
  let : IsProper g := bbMap_proper (hn := hn) hγ hsum
  let : IsIntegral g.image := image_integral g
  have hey : g.toImage p = genericPoint g.image := by
    apply IsGenericPoint.eq _ (genericPoint_spec g.image)
    have hp := (genericPoint_spec P).image g.toImage.continuous
    rw [Set.image_univ, g.toImage.denseRange.closure_eq] at hp
    exact hp
  let E := g.image.presheaf.stalk (g.toImage p)
  let F := (P).functionField
  have hE : IsField (g.image.presheaf.stalk (g.toImage p)) := by
    rw [hey]
    exact Field.toIsField g.image.functionField
  let : Field E := hE.toField
  let φ : E →+* F := (g.toImage.stalkMap p).hom
  let q : ProjectiveSpectrum B := p
  have hq : q = bbGeneric := (genericPoint_spec P).eq (bbGeneric_spec (K := K))
  have h1 : X (1 : Fin 2) ∉ q.asHomogeneousIdeal.toIdeal := by
    rw [hq]
    exact fun h => X_ne_zero _ (Ideal.mem_bot.mp h)
  let U := Proj.basicOpen B (X 1)
  have hp : p ∈ U := h1
  let : Nonempty U := ⟨⟨p, hp⟩⟩
  let : IsFractionRing Γ(P, U) F := functionField_isFractionRing_of_isAffineOpen P U
    (Proj.isAffineOpen_basicOpen B _ (isHomogeneous_X K 1) Nat.one_pos)
  let R := AtPrime B q.asHomogeneousIdeal.toIdeal
  let θ := Proj.stalkIso' B q
  let into : R →+* F := θ.symm.toRingHom
  let f := bbSubst K n hn γ
  let hf := @bbSubst_homog K _ _ n hn γ hγ
  let hc := bbSubst_cover K n hn γ hsum
  have ha : 0 < a := by omega
  let j : Fin n := ⟨0, by omega⟩
  let j' : Fin n := ⟨1, by omega⟩
  have hj : f (X j) = X 1 ^ a := by
    change bbSubst K n hn γ (X j) = _
    rw [bbSubst, eval₂Hom_X', show j.succ = 1 from
      Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < n + 1)).symm, bbForm_one]
  have hj' : f (X j') = -((γ 0 : MvPolynomial (Fin 2) K) * (X 0 + X 1) ^ a) := by
    change bbSubst K n hn γ (X j') = _
    rw [bbSubst, eval₂Hom_X', show j'.succ = 2 from
      Fin.ext (Nat.mod_eq_of_lt (by omega : 2 < n + 1)).symm, bbForm_two]
  let q' := scaledPoint f hf ha hc q
  have hden : X j ∈ q'.asHomogeneousIdeal.toIdeal.primeCompl := by
    change f (X j) ∉ q.asHomogeneousIdeal.toIdeal
    rw [hj]
    exact fun hz => h1 (q.isPrime.mem_of_pow_mem _ hz)
  have hrange (z : AtPrime A q'.asHomogeneousIdeal.toIdeal) :
      into (scaledLocal f hf ha hc q z) ∈ φ.fieldRange := by
    have h := stalk_comp_factors g.toImage g.imageι g g.toImage_imageι p
      ((Proj.stalkIso A q').inv z)
    have he : g.stalkMap p ((Proj.stalkIso A q').inv z) = into (scaledLocal f hf ha hc q z) := by
      change (scaledSheafed f hf ha hc).hom.stalkMap q _ = _
      rw [← scaled_stalk f hf ha hc q]
      change θ.symm (scaledLocal f hf ha hc q
        ((Proj.stalkIso' A q') ((Proj.stalkIso' A q').symm z))) = _
      exact congrArg (fun w => θ.symm (scaledLocal f hf ha hc q w))
        ((Proj.stalkIso' A q').apply_symm_apply z)
    exact he ▸ h
  obtain ⟨e, hC, hX⟩ := line_chart K 1 0 (by decide)
  let eΓ : Polynomial K ≃+* Γ(P, U) := e.trans
    (Proj.basicOpenIsoAway B _ (isHomogeneous_X K 1) Nat.one_pos).commRingCatIsoToRingEquiv
  have eΓ_germ (v : Polynomial K) : algebraMap Γ(P, U) F (eΓ v) =
      into (HomogeneousLocalization.mapId B (Submonoid.powers_le.mpr h1) (e v)) := by
    change (P).presheaf.germ U p hp (Proj.awayToSection B (X 1) (e v)) = _
    exact congrArg (fun m => m (e v)) (ProjectiveSpectrum.Proj.awayToSection_germ B (X 1) q h1)
  let cA (c : K) : AtPrime A q'.asHomogeneousIdeal.toIdeal :=
    fromZeroRingHom A _ (algebraMap K (A 0) c)
  let cB (c : K) : R := fromZeroRingHom B _ (algebraMap K (B 0) c)
  have hC' (c : K) : algebraMap Γ(P, U) F (eΓ (Polynomial.C c)) = into (cB c) := by
    rw [eΓ_germ, hC]
    rfl
  have hC_range (c : K) : algebraMap Γ(P, U) F (eΓ (Polynomial.C c)) ∈ φ.fieldRange := by
    rw [hC']
    have he : scaledLocal f hf ha hc q (cA c) = cB c := by
      apply val_injective
      change Localization.mk (f (C c)) ⟨f 1, _⟩ = Localization.mk (C c) ⟨1, _⟩
      rw [show f (C c) = C c from eval₂Hom_C _ _ _]
      congr 1
      exact Subtype.ext (map_one f)
    rw [← he]
    exact hrange _
  let t : R := mk ⟨1, ⟨X 0, isHomogeneous_X K 0⟩, ⟨X 1, isHomogeneous_X K 1⟩, h1⟩
  have ht : algebraMap Γ(P, U) F (eΓ Polynomial.X) = into t := by
    rw [eΓ_germ, hX]
    rfl
  let ratio (z : A 1) : AtPrime A q'.asHomogeneousIdeal.toIdeal :=
    mk ⟨1, z, ⟨X j, isHomogeneous_X K j⟩, hden⟩
  have ht_range : (algebraMap Γ(P, U) F (eΓ Polynomial.X)) ^ a ∈ φ.fieldRange := by
    rw [ht, ← map_pow]
    have he : scaledLocal f hf ha hc q (ratio (referenceForm K n)) = t ^ a := by
      apply val_injective
      rw [val_pow]
      change Localization.mk (f (zeroSumCoord K n 0)) ⟨f (X j), _⟩ =
        (Localization.mk (X 0) ⟨X 1, h1⟩) ^ a
      rw [Localization.mk_pow]
      congr 1
      · exact (bbSubst_coord K n hn γ hsum 0).trans (bbForm_zero K n hn γ)
      · exact Subtype.ext hj
    rw [← he]
    exact hrange _
  have h1t_range : (1 + algebraMap Γ(P, U) F (eΓ Polynomial.X)) ^ a ∈ φ.fieldRange := by
    let w : R := mk ⟨1, ⟨X 0 + X 1, (isHomogeneous_X K 0).add (isHomogeneous_X K 1)⟩,
      ⟨X 1, isHomogeneous_X K 1⟩, h1⟩
    have hw : 1 + t = w := by
      apply val_injective
      rw [val_add, val_one]
      change 1 + Localization.mk (X 0) ⟨X 1, h1⟩ = Localization.mk (X 0 + X 1) ⟨X 1, h1⟩
      conv_lhs =>
        arg 1
        rw [← Localization.mk_self ⟨X 1, h1⟩]
      exact ((Localization.mkAddMonoidHom
        (⟨X 1, h1⟩ : q.asHomogeneousIdeal.toIdeal.primeCompl)).map_add (X 1) (X 0)).symm.trans
        (congrArg (fun z => Localization.mk z ⟨X 1, h1⟩) (add_comm _ _))
    have he : scaledLocal f hf ha hc q (ratio ⟨X j', isHomogeneous_X K j'⟩) =
        -(cB (γ 0) * w ^ a) := by
      apply val_injective
      rw [val_neg, val_mul, val_pow]
      change Localization.mk (f (X j')) ⟨f (X j), _⟩ =
        -(algebraMap (MvPolynomial (Fin 2) K) _ (C (γ 0 : K)) *
          (Localization.mk (X 0 + X 1) ⟨X 1, h1⟩) ^ a)
      rw [Localization.mk_pow, ← Algebra.smul_def, Localization.smul_mk, Localization.neg_mk]
      exact congrArg₂ Localization.mk (by simpa [Algebra.smul_def] using hj') (Subtype.ext hj)
    have hcγ : into (cB (γ 0)) ∈ φ.fieldRange := hC' _ ▸ hC_range _
    have hne : into (cB (γ 0)) ≠ 0 := by
      rw [← hC']
      exact fun h0 => Int.cast_ne_zero.mpr (hγ 0 (by omega))
        (Polynomial.C_injective (eΓ.injective ((IsFractionRing.injective Γ(P, U) F)
          (h0.trans (by simp)))))
    have hmul := hrange (ratio ⟨X j', isHomogeneous_X K j'⟩)
    rw [he, map_neg, map_mul, map_pow] at hmul
    rw [ht, ← map_one into, ← map_add, hw]
    have hh := φ.fieldRange.div_mem (φ.fieldRange.neg_mem hmul) hcγ
    rwa [neg_neg, mul_comm, mul_div_cancel_right₀ _ hne] at hh
  have hsur := field_surj_of_power_ratios eΓ φ ha hC_range ht_range h1t_range
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨φ.injective, hsur⟩

end FunctionField

end

end AbcDConjecture.Threshold.BinaryCurve
