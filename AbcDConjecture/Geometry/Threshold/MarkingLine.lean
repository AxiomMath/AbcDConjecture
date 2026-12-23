/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Geometry.Threshold.ChartedSections
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.MarkedLineSNC
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Representation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Sets.Opens

/-! # Tensoring the equations of a reduced projective-line marking -/

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw)
open AbcDConjecture.Transcendence (LineBundle)
open AbcDConjecture.Vojta.Comparison (Represents coord raw raw_coord raw_reg lift_global)
open scoped nonZeroDivisors

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

section Charts

variable (k : Type) [Field k]

local notation "A" => homogeneousSubmodule (Fin 2) k
local notation "P" => Proj A
local notation "U" => referenceChart k 2

private def axisForm (i : Fin 2) : A 1 := ⟨X i, isHomogeneous_X k i⟩

/-- The homogenization of `t - c` on the chart at `i`. -/
private def pointForm (i j : Fin 2) (c : k) : A 1 := axisForm k j - c • axisForm k i

/-- On the `i`-chart of the projective line, the independent ratio is the single
polynomial variable, and dehomogenizing `X j - c • X i` gives `t - c`. -/
private lemma pointForm_chart (i j : Fin 2) (hji : j ≠ i) :
    ∃ e : Polynomial k ≃+* Γ(P, U i),
      ∀ c, chartLinearSection k 2 i (pointForm k i j c) = e (Polynomial.X - Polynomial.C c) := by
  classical
  let : Unique {l : Fin 2 // l ≠ i} :=
    { default := ⟨j, hji⟩
      uniq l := by
        have hi := i.isLt
        have hj := j.isLt
        have hl := l.val.isLt
        have hj' : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        have hl' : l.val.val ≠ i.val := fun h ↦ l.property (Fin.ext h)
        apply Subtype.ext
        apply Fin.ext
        change l.val.val = j.val
        omega }
  obtain ⟨e, heC, heX⟩ := projective_chart k (Fin 2) i
  let E := (Proj.basicOpenIsoAway A (X i) (isHomogeneous_X k i) Nat.one_pos)
    |>.commRingCatIsoToRingEquiv
  let b := MvPolynomial.uniqueAlgEquiv k {l : Fin 2 // l ≠ i}
  refine ⟨b.symm.toRingEquiv.trans (e.trans E), fun c ↦ ?_⟩
  have hX : b (X ⟨j, hji⟩) = Polynomial.X := by simp [b]
  have hC : b (C c) = Polynomial.C c := b.commutes c
  change chartLinearSection k 2 i (pointForm k i j c) = E (e (b.symm (_ - _)))
  rw [map_sub, ← hX, ← hC, b.symm_apply_apply, b.symm_apply_apply, map_sub, heX, heC,
    map_sub, pointForm, map_sub]
  congr 1
  change E (chartLinearFraction k 2 i (c • axisForm k i)) = E (_)
  apply congrArg E
  apply val_injective
  simp only [chartLinearFraction, val_mk, Localization.mk_eq_mk']
  let T := Localization.Away (X i : MvPolynomial (Fin 2) k)
  let m : Submonoid.powers (X i : MvPolynomial (Fin 2) k) := ⟨X i, Submonoid.mem_powers _⟩
  change IsLocalization.mk' T (c • X i) m =
    algebraMap (Away A (X i)) T (algebraMap (A 0) (Away A (X i)) (algebraMap k (A 0) c))
  rw [← IsScalarTower.algebraMap_apply (A 0) (Away A (X i)) T,
    IsScalarTower.algebraMap_apply (A 0) (MvPolynomial (Fin 2) k) T,
    SetLike.GradeZero.algebraMap_apply, SetLike.GradeZero.coe_algebraMap,
    IsLocalization.mk'_eq_iff_eq_mul, smul_eq_C_mul, map_mul]
  rfl

/-- Over an algebraically closed field every maximal ideal in one variable is generated
by a monic linear polynomial. -/
private lemma polynomial_maximal_linear [IsAlgClosed k] (J : Ideal (Polynomial k))
    (hJ : J.IsMaximal) : ∃ c : k, J = Ideal.span {Polynomial.X - Polynomial.C c} := by
  obtain ⟨p, hp⟩ := Submodule.IsPrincipal.principal J
  have hi := (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
    (Polynomial.not_isField k)).mpr (hp ▸ hJ)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p
    (by rw [IsAlgClosed.degree_eq_one_of_irreducible k hi]; decide)
  refine ⟨c, hJ.eq_of_le (PrincipalIdealRing.isMaximal_of_irreducible
    (Polynomial.irreducible_X_sub_C c)).ne_top ?_⟩
  rw [hp, Ideal.span_singleton_le_span_singleton]
  exact Polynomial.dvd_iff_isRoot.mpr hc

/-- The local equation of a closed point is a simple linear parameter there, and is a unit
at every other point. A chart containing the latter point can be chosen freely when the
point lies outside the chart of the root. -/
private lemma exists_pointForm [IsAlgClosed k] (z : P) (hz : IsClosed {z}) :
    ∃ a : A 1, ∀ x : P, ∃ (i : Fin 2) (hx : x ∈ (U i).1),
      let t := (P).presheaf.germ (U i).1 x hx (chartLinearSection k 2 i a)
      (x = z → Ideal.span {t} = IsLocalRing.maximalIdeal ((P).presheaf.stalk x) ∧ t ≠ 0) ∧
      (x ≠ z → IsUnit t) := by
  classical
  obtain ⟨i, hi⟩ := exists_mem_referenceChart k 2 z
  let j := i.rev
  have hji : j ≠ i := by
    have hi' := i.isLt
    simp only [j, Fin.ne_iff_vne, Fin.val_rev]
    omega
  obtain ⟨e, he⟩ := pointForm_chart k i j hji
  have hU : IsAffineOpen (U i).val := (U i).property
  let p := hU.primeIdealOf ⟨z, hi⟩
  have hp : p.asIdeal.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨z, hi⟩ hz
  have hq : (p.asIdeal.map e.symm.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv e.symm
  obtain ⟨c, hc⟩ := polynomial_maximal_linear k _ hq
  let a := pointForm k i j c
  have hcut : p.asIdeal = Ideal.span {chartLinearSection k 2 i a} := by
    have h := congrArg (Ideal.map e.toRingHom) hc
    have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ :=
      RingHom.ext e.apply_symm_apply
    rw [Ideal.map_map, hid, Ideal.map_id, Ideal.map_span, Set.image_singleton] at h
    exact h.trans (congrArg (fun f ↦ Ideal.span {f}) (he c).symm)
  refine ⟨a, fun x ↦ ?_⟩
  by_cases hx : x ∈ (U i).val
  · refine ⟨i, hx, ?_, ?_⟩
    · intro h
      subst x
      let g := (P).presheaf.germ (U i).1 z hi
      let : Algebra Γ(P, U i) ((P).presheaf.stalk z) := g.hom.toAlgebra
      have := hU.isLocalization_stalk ⟨z, hi⟩
      have hm := IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal ((P).presheaf.stalk z)
      rw [hcut, Ideal.map_span, Set.image_singleton] at hm
      refine ⟨hm, ?_⟩
      have : IsDomain Γ(P, U i) := Function.Injective.isDomain e.symm e.symm.injective
      have hinj := IsLocalization.injective ((P).presheaf.stalk z)
        (show p.asIdeal.primeCompl ≤ (Γ(P, U i))⁰ from le_nonZeroDivisors_of_noZeroDivisors
          fun h ↦ h p.asIdeal.zero_mem)
      intro h
      have hzero : chartLinearSection k 2 i a = 0 := hinj (h.trans (map_zero g.hom).symm)
      apply Polynomial.X_sub_C_ne_zero c
      apply e.injective
      rw [map_zero, ← he c]
      exact hzero
    · intro hne
      let q := hU.primeIdealOf ⟨x, hx⟩
      let g := (P).presheaf.germ (U i).1 x hx
      let : Algebra Γ(P, U i) ((P).presheaf.stalk x) := g.hom.toAlgebra
      have := hU.isLocalization_stalk ⟨x, hx⟩
      apply (IsLocalization.AtPrime.isUnit_to_map_iff ((P).presheaf.stalk x) q.asIdeal _).mpr
      intro hmem
      have hpq : p.asIdeal ≤ q.asIdeal := by
        rw [hcut, Ideal.span_le, Set.singleton_subset_iff]
        exact hmem
      have hpq' := PrimeSpectrum.ext (hp.eq_of_le q.isPrime.ne_top hpq)
      exact hne ((hU.fromSpec_primeIdealOf ⟨x, hx⟩).symm.trans
        ((congrArg hU.fromSpec hpq'.symm).trans (hU.fromSpec_primeIdealOf ⟨z, hi⟩)))
  · obtain ⟨l, hl⟩ := exists_mem_referenceChart k 2 x
    have hix : X i ∈ x.asHomogeneousIdeal.toIdeal := by
      rw [referenceChart_val] at hx
      exact not_not.mp hx
    have hlj : l = j := by
      have hli : l ≠ i := fun h ↦ hx (h ▸ hl)
      have hp := i.isLt
      have hq := l.isLt
      have hr := j.isLt
      have hli' : l.val ≠ i.val := fun h ↦ hli (Fin.ext h)
      have hji' : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      apply Fin.ext
      omega
    have hjx : X j ∉ x.asHomogeneousIdeal.toIdeal := by
      rwa [hlj, referenceChart_val] at hl
    refine ⟨l, hl, (fun h ↦ (hx (h.symm ▸ hi)).elim), fun _ ↦ ?_⟩
    apply (isUnit_germ_chartLinearSection k 2 l a x hl).mpr
    change a.val ∉ x.asHomogeneousIdeal.toIdeal
    intro ha
    have hmul : C c * X i ∈ x.asHomogeneousIdeal.toIdeal :=
      (x.asHomogeneousIdeal.toIdeal).mul_mem_left _ hix
    change X j - c • X i ∈ x.asHomogeneousIdeal.toIdeal at ha
    rw [smul_eq_C_mul] at ha
    exact hjx (by simpa only [sub_add_cancel] using (x.asHomogeneousIdeal.toIdeal).add_mem ha hmul)

end Charts

/-- Two choices of frame in the same stalk differ by a unit, so the principal ideal
of the section is independent of the choice. -/
private lemma span_linearEquiv {R : Type} [CommRing R] (e : R ≃ₗ[R] R) (r : R) :
    Ideal.span {e r} = Ideal.span {r} := by
  have he (a : R) : e a = e 1 * a := by
    simpa [smul_eq_mul, mul_comm] using e.map_smul a 1
  obtain ⟨b, hb⟩ := e.surjective 1
  have hu : IsUnit (e 1) := isUnit_iff_dvd_one.mpr ⟨b, hb.symm.trans (he b)⟩
  rw [he r, Ideal.span_singleton_mul_left_unit hu]

/-- A product of distinct linear forms cuts out the reduced marking, with local order one
at each marked point. The empty product is the constant unit section. -/
public theorem marking_line (k : Type) [Field k]
    [IsAlgClosed k] [CharZero k] (D : Finset (Proj (homogeneousSubmodule (Fin 2) k)))
    (hD : ∀ z ∈ D, IsClosed {z}) (H : (Proj (homogeneousSubmodule (Fin 2) k)).Modules)
    (hH : Vojta.LineOf (referenceDivisor k 2) H) :
    Vojta.LineOf (.vanishingIdeal (.closure (D : Set _))) (Vojta.tensorPow H D.card) := by
  classical
  let A := homogeneousSubmodule (Fin 2) k
  let P := Proj A
  let K := referenceO1 k 2
  let : IsIntegral P := polynomial_proj_isIntegral k (Fin 2)
  let G := (Scheme.Modules.pullback (𝟙 P)).obj H
  have hK : Represents K H := reference_represents (k := k) (n := 2) (by decide) hH
  let L := Vojta.tensorPow H D.card
  have hL : Represents (K ^ D.card) L := hK.pow _
  have hLline := hL.line
  obtain ⟨eH⟩ := hK
  let eG := (Scheme.Modules.pullbackId P).app H ≪≫ eH
  obtain ⟨s, hs⟩ := charted_sections k 2 (by decide) H hH (𝟙 P)
  choose a ha using fun z : ↥D ↦ exists_pointForm k z (hD z z.property)
  let r (z : ↥D) : Raw P := raw eG (s (a z))
  have hlocal (z : ↥D) (x : P) :
      (Ideal.span {r z x} = if x = z.val then IsLocalRing.maximalIdeal (P.presheaf.stalk x)
        else ⊤) ∧ r z x ≠ 0 := by
    obtain ⟨i, hi, hm, hu⟩ := ha z x
    let t := P.presheaf.germ (referenceChart k 2 i).1 x hi (chartLinearSection k 2 i (a z))
    let : Module (P.presheaf.stalk x) (G.presheaf.stalk x : Type) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := P.presheaf) (M := G.val) x
    obtain ⟨b, hb⟩ := hs x i hi
    let g : G.presheaf.stalk x := G.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) (s (a z))
    let F := b.symm.trans (coord eG x)
    have hbt : b g = t := by
      have h := hb (a z)
      rw [Scheme.Hom.stalkMap_id] at h
      change b g = (𝟙 (P.presheaf.stalk x)) t at h
      rwa [CommRingCat.id_apply] at h
    have hF : F t = r z x := by
      rw [← hbt]
      change coord eG x (b.symm (b g)) = _
      exact (congrArg (fun u : G.presheaf.stalk x ↦ coord eG x u)
        (b.symm_apply_apply g)).trans (raw_coord eG (s (a z)) x (TopologicalSpace.Opens.mem_top x))
    rw [← hF, span_linearEquiv]
    by_cases hx : x = z.val
    · exact ⟨by rw [ite_eq_left hx]; exact (hm hx).1, fun h ↦ (hm hx).2
        (F.injective (h.trans (map_zero F).symm))⟩
    · exact ⟨by rw [ite_eq_right hx]; exact Ideal.span_singleton_eq_top.mpr (hu hx),
        fun h ↦ (hu hx).ne_zero (F.injective (h.trans (map_zero F).symm))⟩
  let R : Raw P := ∏ z : ↥D, r z
  have hreg : (K ^ D.card).Reg R := by
    have h := LineBundle.reg_prod (I := (Finset.univ : Finset ↥D)) (N := fun _ ↦ K)
      (f := r) (fun z _ ↦ raw_reg eG (s (a z)))
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using h
  obtain ⟨eL⟩ := hL
  obtain ⟨t, ht⟩ := lift_global eL hreg
  refine ⟨hLline, t, fun x ↦ ⟨coord eL x, ?_⟩⟩
  let g := coord eL x (L.presheaf.germ ⊤ x (TopologicalSpace.Opens.mem_top x) t)
  change Vojta.idealAt _ x = Ideal.span {g} ∧ g ∈ (P.presheaf.stalk x)⁰
  have hg : g = R x :=
    (raw_coord eL t x (TopologicalSpace.Opens.mem_top x)).trans (congrFun ht x)
  rw [hg]
  have hR : R x = ∏ z : ↥D, r z x := Finset.prod_apply _ _ _
  rw [hR]
  have hfactor (z : ↥D) (hx : x ≠ z.val) : IsUnit (r z x) :=
    Ideal.span_singleton_eq_top.mp (by rw [(hlocal z x).1, ite_eq_right hx])
  refine ⟨?_, mem_nonZeroDivisors_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr
    (fun z _ ↦ (hlocal z x).2))⟩
  obtain ⟨hm, hu⟩ := marking_idealAt D hD x
  by_cases hx : x ∈ D
  · let z : ↥D := ⟨x, hx⟩
    have hu' : IsUnit (∏ w ∈ Finset.univ.erase z, r w x) := IsUnit.prod_iff.mpr fun w hw ↦
      hfactor w (fun h ↦ (Finset.ne_of_mem_erase hw) (Subtype.ext h.symm))
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ z), Ideal.span_singleton_mul_left_unit hu',
      (hlocal z x).1, ite_eq_left (show x = z.val from rfl)]
    exact hm hx
  · rw [hu hx, eq_comm, Ideal.span_singleton_eq_top]
    exact IsUnit.prod_univ_iff.mpr fun z ↦ hfactor z (fun h ↦ hx (h.symm ▸ z.property))

end

end AbcDConjecture.Threshold
