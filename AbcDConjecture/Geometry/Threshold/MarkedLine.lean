/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Threshold.CurveNumerical
public import AbcDConjecture.Geometry.Threshold.ProjectiveModel
import AbcDConjecture.Geometry.Threshold.ChartRing
import AbcDConjecture.Geometry.Threshold.MarkedLineResolution
import AbcDConjecture.Geometry.Threshold.MarkingLine
import AbcDConjecture.Geometry.Threshold.ModelProperties
import AbcDConjecture.Geometry.Threshold.ProjCoefficientMap
import AbcDConjecture.Geometry.Threshold.ReferenceCharts
import AbcDConjecture.Geometry.Threshold.ReferenceLine
import AbcDConjecture.Geometry.Threshold.ReferencePresentation
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.CartierLine
import AbcDConjecture.Vojta.Comparison.Curves
import AbcDConjecture.Vojta.Comparison.LineBundle
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Comparison.Volume
import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.Comparison.LogCanonical
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.LineBundle.RationalFunctions
import AbcDConjecture.Vojta.Geometry.Numerical.CurveDegree
import AbcDConjecture.Vojta.Geometry.Numerical.NumericalFacts
import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Ring.Units
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sheaves.SheafCondition.Sites
import Mathlib.Topology.Sober

/-! # Degree, bigness and slopes on a marked projective line -/

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Threshold

attribute [local instance] MvPolynomial.gradedAlgebra

open TopologicalSpace Topology

section ProjectiveLine

variable (k : Type) [Field k]

local notation "P" => Proj (homogeneousSubmodule (Fin 2) k)
local notation "A" => homogeneousSubmodule (Fin 2) k

private theorem chart_polynomial (i : Fin 2) :
    Nonempty (HomogeneousLocalization.Away A (X i) ≃+* Polynomial k) := by
  let : Unique {j : Fin 2 // j ≠ i} :=
    { default := ⟨i.rev, by
        intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_rev] at h'
        omega⟩
      uniq := fun j => by
        apply Subtype.ext
        apply Fin.ext
        have h := Fin.val_ne_of_ne j.property
        change j.val.val = i.rev.val
        simp only [Fin.val_rev]
        omega }
  obtain ⟨e, _, _⟩ := projective_chart k (Fin 2) i
  exact ⟨e.symm.trans (MvPolynomial.uniqueAlgEquiv k _).toRingEquiv⟩

private noncomputable def lineCover : Scheme.OpenCover P :=
  (ProjCoefficientChange.variableCover k (Fin 2)).openCover

private theorem chart_dim (i : (lineCover k).I₀) :
    topologicalKrullDim ((lineCover k).X i) = 1 := by
  change Fin 2 at i
  change topologicalKrullDim (PrimeSpectrum (HomogeneousLocalization.Away A (X i))) = 1
  obtain ⟨e⟩ := chart_polynomial k i
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, e.ringKrullDim]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k)

private noncomputable def lineGeneric : P :=
  show ProjectiveSpectrum A from ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance, by
    intro h
    have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem A Nat.one_pos (isHomogeneous_X k 0))
    change X (0 : Fin 2) ∈ (⊥ : Ideal (MvPolynomial (Fin 2) k)) at hx
    exact X_ne_zero 0 (Ideal.mem_bot.mp hx)⟩

private theorem generic_projectiveLine : IsGenericPoint (lineGeneric k) Set.univ := by
  change closure ({lineGeneric k} : Set (ProjectiveSpectrum A)) = Set.univ
  exact Set.eq_univ_iff_forall.mpr fun y =>
    (ProjectiveSpectrum.le_iff_mem_closure A (lineGeneric k) y).mp
      (show (⊥ : HomogeneousIdeal A) ≤ _ from bot_le)

/-- The polynomial projective line is integral. -/
public theorem projectiveLine_integral : IsIntegral P := by
  have hr : IsReduced P := by
    rw [IsReduced.iff_of_openCover _ (lineCover k)]
    intro i
    change Fin 2 at i
    change IsReduced (Spec (.of (HomogeneousLocalization.Away A (X i))))
    rw [affine_isReduced_iff]
    obtain ⟨e⟩ := chart_polynomial k i
    have : IsDomain (HomogeneousLocalization.Away A (X i)) :=
      Function.Injective.isDomain e e.injective
    infer_instance
  have : IrreducibleSpace P := (irreducibleSpace_def _).mpr (generic_projectiveLine k).isIrreducible
  exact isIntegral_of_irreducibleSpace_of_isReduced _

attribute [local instance] specializationOrder

private theorem dim_eq_points (T : Scheme.{0}) : topologicalKrullDim T = Order.krullDim T :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T))

/-- The polynomial projective line has Krull dimension one. -/
public theorem projectiveLine_dim : topologicalKrullDim P = 1 := by
  apply le_antisymm
  · rw [dim_eq_points, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x => ?_
    let U := lineCover k
    let i := U.idx x
    obtain ⟨y, hy⟩ : ∃ y, U.f i y = x := U.covers x
    have he : IsOpenEmbedding (U.f i) := (U.f i).isOpenEmbedding
    rw [← hy, he.coheight_eq (U.f i)]
    exact (Order.coheight_le_krullDim y).trans ((dim_eq_points _).symm.trans (chart_dim k i)).le
  · let U := lineCover k
    let i : U.I₀ := (0 : Fin 2)
    rw [← chart_dim k i]
    exact (U.f i).isOpenEmbedding.isInducing.topologicalKrullDim_le

end ProjectiveLine

section Differentials

open Opposite PresheafOfModulesOfCommRing
open PresheafOfModulesOfCommRing.DifferentialsConstruction

variable {k : Type} [Field k] {Y : Scheme.{0}}

private noncomputable def coefficientPresheaf (π : Y ⟶ Spec (.of k)) :
    (Functor.const Y.Opensᵒᵖ).obj (.of k) ⟶ Y.presheaf where
  app U := (Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ U.unop le_top
  naturality U V f := by
    change 𝟙 (CommRingCat.of k) ≫ ((Scheme.ΓSpecIso (.of k)).inv ≫
      π.appLE ⊤ V.unop le_top) = ((Scheme.ΓSpecIso (.of k)).inv ≫
      π.appLE ⊤ U.unop le_top) ≫ Y.presheaf.map f
    rw [Category.id_comp, Category.assoc]
    exact congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) (π.appLE_map le_top f).symm

private def forgetBaseDerivation (π : Y ⟶ Spec (.of k))
    {M : PresheafOfModulesOfCommRing Y.presheaf} :
    M.Derivation' (coefficientPresheaf π) ≃ M.Derivation π.c where
  toFun d :=
    { d := d.d
      d_mul := d.d_mul
      d_map := d.d_map
      d_app {U} a := by
        let : Subsingleton (Spec (.of k) : Scheme) :=
          inferInstanceAs (Subsingleton (PrimeSpectrum k))
        obtain h | h := eq_bot_or_eq_top U.unop
        · have h' : U = op ⊥ := by rw [← h, op_unop]
          subst U
          have ha : a = 0 := Subsingleton.elim _ _
          rw [ha, map_zero, map_zero]
        · have h' : U = op ⊤ := by rw [← h, op_unop]
          subst U
          let E := Scheme.ΓSpecIso (.of k)
          have ha := d.d_app (X := op ⊤) (E.hom a)
          change d.d (((Scheme.ΓSpecIso (.of k)).inv ≫
            π.appLE ⊤ (π ⁻¹ᵁ ⊤) le_rfl) (E.hom a)) = 0 at ha
          rw [π.appLE_eq_app, CommRingCat.comp_apply, CommRingCat.inv_hom_apply] at ha
          exact ha }
  invFun d :=
    { d := d.d
      d_mul := d.d_mul
      d_map := d.d_map
      d_app {U} a := by
        change d.d (Y.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op
          (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a))) = 0
        have ha := d.d_app (X := op ⊤) ((Scheme.ΓSpecIso (.of k)).inv a)
        change d.d (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) = 0 at ha
        rw [d.d_map, ha]
        exact map_zero _ }
  left_inv d := by ext; rfl
  right_inv d := by ext; rfl

private noncomputable def lineDifferentialPresheaf (π : Y ⟶ Spec (.of k)) :
    PresheafOfModulesOfCommRing Y.presheaf := relativeDifferentials' (coefficientPresheaf π)

private noncomputable def lineDifferentials (π : Y ⟶ Spec (.of k)) : Y.Modules :=
  (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj (lineDifferentialPresheaf π)

private noncomputable def lineDifferentialUnit (π : Y ⟶ Spec (.of k)) :
    lineDifferentialPresheaf π ⟶ (lineDifferentials π).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app _

private noncomputable def lineDifferentialDerivation (π : Y ⟶ Spec (.of k)) :
    Derivation (lineDifferentials π).val π.c :=
  (forgetBaseDerivation π (derivation' (coefficientPresheaf π))).postcomp (lineDifferentialUnit π)

private theorem lineDifferentials_isKaehler (π : Y ⟶ Spec (.of k)) :
    Vojta.IsKaehlerDifferentialSheaf π (lineDifferentials π) := by
  refine ⟨lineDifferentialDerivation π, fun N => ?_⟩
  let E : (lineDifferentials π ⟶ N) ≃ (lineDifferentialPresheaf π ⟶ N.val) :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv _ _
  let d := derivation' (coefficientPresheaf π)
  let H := isUniversal' (coefficientPresheaf π)
  let G : (lineDifferentialPresheaf π ⟶ N.val) ≃ Derivation' N.val (coefficientPresheaf π) :=
    { toFun := d.postcomp
      invFun := H.desc
      left_inv := fun h => H.postcomp_injective _ _ (H.fac _)
      right_inv := H.fac }
  let F := E.trans (G.trans (forgetBaseDerivation π))
  have hF : (fun h : lineDifferentials π ⟶ N =>
      (lineDifferentialDerivation π).postcomp h.val) = F := by
    funext h
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext U
    apply AddMonoidHom.ext
    intro a
    change (h.val.app U) ((lineDifferentialUnit π).app U (d.d a)) = (E h).app U (d.d a)
    rw [show E h = lineDifferentialUnit π ≫ h.val by
      exact (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv_unit _ _ h]
    rfl
  rw [hF]
  exact F.bijective

private theorem exteriorPower_one (M : Y.Modules) : Vojta.IsExteriorPower M M 1 := by
  let a : Vojta.Alt M M 1 :=
    { app := fun U => AlternatingMap.ofSubsingleton _ _ _ 0 LinearMap.id
      natural := fun i v => rfl }
  refine ⟨a, fun N b => ?_⟩
  let h : M ⟶ N := ⟨{
    app := fun U => ModuleCat.ofHom ((AlternatingMap.ofSubsingleton _ _ _ (0 : Fin 1)).symm
      (b.app U.unop))
    naturality := fun {U V} i => by
      ext s
      exact (b.natural i.unop fun _ => s).symm }⟩
  refine ⟨h, fun U v => ?_, fun g hg => ?_⟩
  · change b.app U (fun _ => v 0) = b.app U v
    congr 1
    exact funext fun i => congrArg v (Subsingleton.elim _ _)
  · apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    ext s
    exact hg U.unop (fun _ => s)

private def differentialOn {π : Y ⟶ Spec (.of k)} {M : Y.Modules}
    (d : Derivation M.val π.c) (U : Y.Opens) : Γ(Y, U) →+ Γ(M, U) := d.d

private theorem differential_transition {π : Y ⟶ Spec (.of k)} {M : Y.Modules}
    (d : Derivation M.val π.c) (U : Y.Opens) (u v : Γ(Y, U)) (h : u * v = 1) :
    differentialOn d U v = -(v ^ 2) • differentialOn d U u := by
  have h₁ : u • differentialOn d U v + v • differentialOn d U u = 0 := by
    calc
      _ = differentialOn d U (u * v) := (d.d_mul (X := op U) u v).symm
      _ = 0 := h.symm ▸ d.d_one (op U)
  have h₂ := congrArg (v • ·) h₁
  rw [smul_add, smul_smul, smul_smul, mul_comm v u, h, one_smul, smul_zero, ← pow_two] at h₂
  rw [neg_smul, eq_neg_iff_add_eq_zero.mpr h₂]

private theorem basis_smul_bijective {R Z : Type} [Semiring R] [AddCommMonoid Z]
    [Module R Z] (b : Module.Basis (Fin 1) R Z) :
    Function.Bijective (fun a : R => a • b 0) := by
  let E := b.equiv (Module.Basis.singleton (Fin 1) R) (Equiv.refl _)
  have h : E (b 0) = 1 := (b.equiv_apply _ _ _).trans (Module.Basis.singleton_apply _ _ _)
  have he (a : R) : E (a • b 0) = a := by rw [map_smul, h, smul_eq_mul, mul_one]
  exact ⟨fun x y eq => (he x).symm.trans ((congrArg E eq).trans (he y)),
    fun z => ⟨E z, E.injective (he (E z))⟩⟩

private theorem affineOver_locallyBijective {U : Y.Opens} (hU : IsAffineOpen U)
    {F G : (Over U)ᵒᵖ ⥤ AddCommGrpCat} (g : F ⟶ G)
    (hg : ∀ f : Γ(Y, U), Function.Bijective
      (g.app (op (Over.mk (homOfLE (Y.basicOpen_le f)))))) :
    Presheaf.IsLocallyInjective ((Opens.grothendieckTopology Y).over U) g ∧
      Presheaf.IsLocallySurjective ((Opens.grothendieckTopology Y).over U) g := by
  have covering (Z : Over U) (T : Sieve Z) (H : ∀ (f : Γ(Y, U)) (hf : Y.basicOpen f ≤ Z.left),
      T (Over.homMk (homOfLE hf) : Over.mk (homOfLE (Y.basicOpen_le f)) ⟶ Z)) :
      T ∈ (Opens.grothendieckTopology Y).over U Z := by
    rw [GrothendieckTopology.mem_over_iff]
    intro x hx
    obtain ⟨f, hf, hx'⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (Z.hom.le hx)
    exact ⟨_, homOfLE hf, (Sieve.overEquiv_iff T (homOfLE hf)).mpr (H f hf), hx'⟩
  constructor
  · constructor
    intro Z a b h
    apply covering
    intro f hf
    let m : Over.mk (homOfLE (Y.basicOpen_le f)) ⟶ Z.unop := Over.homMk (homOfLE hf)
    change F.map m.op a = F.map m.op b
    apply (hg f).injective
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
  · constructor
    intro Z a
    apply covering
    intro f hf
    let m : Over.mk (homOfLE (Y.basicOpen_le f)) ⟶ Z := Over.homMk (homOfLE hf)
    exact (hg f).surjective (G.map m.op a)

private theorem polynomialDifferentialBasis (B : Type) [CommRing B]
    [Algebra k B] [Algebra (Polynomial k) B] [IsScalarTower k (Polynomial k) B]
    [Algebra.FormallyEtale (Polynomial k) B] :
    ∃ b : Module.Basis (Fin 1) B (KaehlerDifferential k B),
      b 0 = KaehlerDifferential.D k B (algebraMap (Polynomial k) B Polynomial.X) := by
  let b := (Module.Basis.singleton (Fin 1) (Polynomial k)).map
    (KaehlerDifferential.polynomialEquiv k).symm
  let h := KaehlerDifferential.isBaseChange_of_formallyEtale k (Polynomial k) B
  refine ⟨h.basis b, ?_⟩
  rw [IsBaseChange.basis_apply]
  simp [b, KaehlerDifferential.polynomialEquiv_symm, KaehlerDifferential.map_D]

end Differentials

section ChartDifferentials

open Opposite PresheafOfModulesOfCommRing.DifferentialsConstruction

variable (k : Type) [Field k]

local notation "P" => Proj (homogeneousSubmodule (Fin 2) k)
local notation "A" => homogeneousSubmodule (Fin 2) k

private noncomputable def differentialChart (i : Fin 2) : (P).Opens := Proj.basicOpen A (X i)

private noncomputable def chartCoefficientHom (i : Fin 2) :
    CommRingCat.of k ⟶ CommRingCat.of (HomogeneousLocalization.Away A (X i)) :=
  CommRingCat.ofHom ((HomogeneousLocalization.fromZeroRingHom A _).comp (algebraMap k (A 0)))

private theorem chartCoefficients (i : Fin 2) :
    (coefficientPresheaf (projection k 2)).app (op (differentialChart k i)) =
      chartCoefficientHom k i ≫ Proj.awayToSection A (X i) := by
  let U := Proj.basicOpen A (X i)
  let f := chartCoefficientHom k i
  have hX : (X i : MvPolynomial (Fin 2) k) ∈ A 1 := isHomogeneous_X k i
  let e := Proj.basicOpenIsoSpec A (X i) hX Nat.one_pos
  have he : U.ι ≫ projection k 2 = Proj.basicOpenToSpec A (X i) ≫ Spec.map f := by
    apply (cancel_epi e.inv).mp
    change e.inv ≫ U.ι ≫ projection k 2 = e.inv ≫ e.hom ≫ Spec.map f
    rw [Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    change Proj.awayι A (X i) hX Nat.one_pos ≫ projection k 2 = _
    rw [projection, Proj.awayι_toSpecZero_assoc A (X i) hX Nat.one_pos, ← Spec.map_comp]
    rfl
  have h := congrArg (fun g : U.toScheme ⟶ Spec (.of k) =>
    (Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ U.topIso.hom) he
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  simp only [Category.assoc] at h
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc] at h
  have hr : f ≫ (Scheme.ΓSpecIso _).inv ≫ (Proj.basicOpenToSpec A (X i)).appTop ≫
      U.topIso.hom = f ≫ Proj.awayToSection A (X i) := by
    calc
      _ = f ≫ (Scheme.ΓSpecIso _).inv ≫
          ((Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection A (X i) ≫ U.topIso.inv) ≫
          U.topIso.hom :=
        congrArg (fun t => f ≫ (Scheme.ΓSpecIso _).inv ≫ t ≫ U.topIso.hom)
          (Proj.basicOpenToSpec_app_top A (X i))
      _ = _ := by simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hr] at h
  have hU : U.ι.appTop ≫ U.topIso.hom =
      (P).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    let t : U = U.ι ''ᵁ ⊤ := by simp
    let a : U.ι ''ᵁ ⊤ ⟶ (⊤ : (P).Opens) := homOfLE le_top
    let b : U ⟶ U.ι ''ᵁ ⊤ := homOfLE t.le
    change (P).presheaf.map a.op ≫ (P).presheaf.map b.op = _
    exact ((P).presheaf.map_comp a.op b.op).symm
  change (Scheme.ΓSpecIso (.of k)).inv ≫ (projection k 2).appTop ≫
    (P).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op = _
  rw [← hU]
  exact h

private noncomputable def chartParameter (i : Fin 2) : Γ(P, differentialChart k i) :=
  chartLinearSection k 2 i ⟨X i.rev, isHomogeneous_X k i.rev⟩

private theorem polynomialChartWithCoefficients (i : Fin 2) :
    let U := differentialChart k i
    letI : Algebra k Γ(P, U) := ((coefficientPresheaf (projection k 2)).app (op U)).hom.toAlgebra
    ∃ e : Polynomial k ≃ₐ[k] Γ(P, U), e Polynomial.X = chartParameter k i := by
  intro U
  let : Algebra k Γ(P, U) := ((coefficientPresheaf (projection k 2)).app (op U)).hom.toAlgebra
  let : Unique {j : Fin 2 // j ≠ i} :=
    { default := ⟨i.rev, by
        have hi := i.isLt
        simp only [Fin.ne_iff_vne, Fin.val_rev]
        omega⟩
      uniq j := by
        have hi := i.isLt
        have hj := j.val.isLt
        have hne : j.val.val ≠ i.val := Fin.val_ne_of_ne j.property
        apply Subtype.ext
        apply Fin.ext
        simp only [Fin.val_rev]
        omega }
  obtain ⟨e, he, hx⟩ := projective_chart k (Fin 2) i
  let a := MvPolynomial.uniqueAlgEquiv k {j : Fin 2 // j ≠ i}
  let b := Proj.basicOpenIsoAway A (X i) (isHomogeneous_X k i) Nat.one_pos
  refine ⟨{ toRingEquiv := a.toRingEquiv.symm.trans (e.trans b.commRingCatIsoToRingEquiv)
            commutes' := fun r => ?_ }, ?_⟩
  · change b.hom (e (a.symm (Polynomial.C r))) =
      (((coefficientPresheaf (projection k 2)).app (op U)) r)
    rw [show a.symm (Polynomial.C r) = MvPolynomial.C r from a.symm.commutes r, he]
    exact (ConcreteCategory.congr_hom (chartCoefficients k i) r).symm
  · change b.hom (e (a.symm Polynomial.X)) = chartParameter k i
    let j : {j : Fin 2 // j ≠ i} := default
    have h : a (X j) = Polynomial.X := by simp [a]
    rw [← h, a.symm_apply_apply, hx]
    rfl

private theorem chartDifferentialBasicFrame (i : Fin 2) (f : Γ(P, differentialChart k i)) :
    let V := (P).basicOpen f
    let r := (P).presheaf.map (homOfLE ((P).basicOpen_le f)).op
    let D := lineDifferentialPresheaf (projection k 2)
    ∃ b : Module.Basis (Fin 1) Γ(P, V) (D.obj (op V) : Type),
      b 0 = (derivation' (coefficientPresheaf (projection k 2))).d (r (chartParameter k i)) := by
  intro V r D
  let U := differentialChart k i
  let π := projection k 2
  let c := coefficientPresheaf π
  let R := Γ(P, U)
  let S := Γ(P, V)
  let : Algebra k R := (c.app (op U)).hom.toAlgebra
  let : Algebra k S := (c.app (op V)).hom.toAlgebra
  let : Algebra R S := r.hom.toAlgebra
  have tower : IsScalarTower k R S := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    change (c.app (op V)).hom = r.hom.comp (c.app (op U)).hom
    have hn : c.app (op V) = c.app (op U) ≫ r :=
      ((Category.id_comp _).symm.trans (c.naturality (homOfLE ((P).basicOpen_le f)).op))
    exact congrArg CommRingCat.Hom.hom hn
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen A _ (isHomogeneous_X k i) Nat.one_pos
  have : IsLocalization.Away f S := hU.isLocalization_basicOpen f
  have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers f)
  obtain ⟨e, he⟩ := polynomialChartWithCoefficients k i
  let : Algebra (Polynomial k) R := e.toRingHom.toAlgebra
  let : Algebra (Polynomial k) S := ((algebraMap R S).comp e.toRingHom).toAlgebra
  have : IsScalarTower (Polynomial k) R S := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k (Polynomial k) S := IsScalarTower.of_algebraMap_eq' (by
    ext a
    calc
      algebraMap k S a = algebraMap R S (algebraMap k R a) := IsScalarTower.algebraMap_apply k R S a
      _ = algebraMap R S (e (Polynomial.C a)) := congrArg (algebraMap R S) (e.commutes a).symm)
  let E : Polynomial k ≃ₐ[Polynomial k] R := { e.toRingEquiv with commutes' := fun _ => rfl }
  have : Algebra.FormallyEtale (Polynomial k) R := Algebra.FormallyEtale.of_equiv E
  have : Algebra.FormallyEtale (Polynomial k) S := Algebra.FormallyEtale.comp _ R _
  obtain ⟨b, hb⟩ := polynomialDifferentialBasis (k := k) S
  change ∃ b : Module.Basis (Fin 1) S (KaehlerDifferential k S),
    b 0 = KaehlerDifferential.D k S (r (chartParameter k i))
  refine ⟨b, hb.trans ?_⟩
  congr 1
  exact congrArg r he

-- A section that freely generates on the basic opens of an affine open gives a frame
-- after sheafification on the over-site.
private theorem affineSheafificationFrame {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U)
    (D : PresheafOfModulesOfCommRing Y.presheaf) (s : D.obj (op U))
    (hs : ∀ f : Γ(Y, U), Function.Bijective
      (fun r : Γ(Y, Y.basicOpen f) =>
        r • (D.map (homOfLE (Y.basicOpen_le f)).op s : D.obj (op (Y.basicOpen f))))) :
    let R := Y.ringCatSheaf
    let M : Y.Modules := (PresheafOfModules.sheafification (𝟙 R.obj)).obj D
    let η : D ⟶ M.val := (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app D
    ∃ e : SheafOfModules.unit (R.over U) ≅ M.over U,
      e.hom.val.app (op (Over.mk (𝟙 U))) (1 : Γ(Y, U)) = η.app (op U) s := by
  intro R M η
  let J := Opens.grothendieckTopology Y
  let F := Over.forget U
  let T := PresheafOfModules.pushforward₀OfCommRingCat F Y.presheaf
  let Q := (R.over U).obj
  let N : PresheafOfModules Q := T.obj D
  let sOver : N.sections :=
    PresheafOfModules.sectionsMk
      (fun Z => D.map Z.unop.hom.op s)
      (fun {Z W} u => by
        change D.map u.unop.left.op (D.map Z.unop.hom.op s) = D.map W.unop.hom.op s
        rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w])
  let g : PresheafOfModules.unit Q ⟶ N := N.unitHomEquiv.symm sOver
  let toAb := PresheafOfModules.toPresheaf Q
  obtain ⟨_, _⟩ := affineOver_locallyBijective hU (toAb.map g) hs
  have hu : J.W ((PresheafOfModules.toPresheaf R.obj).map η) :=
    (PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 R.obj) D).symm ▸
      J.W_toSheafify D.presheaf
  have : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R.obj).map η) :=
    hu.isLocallyInjective
  have : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R.obj).map η) :=
    hu.isLocallySurjective
  have : Presheaf.IsLocallyInjective (J.over U) (toAb.map (T.map η)) :=
    Presheaf.isLocallyInjective_whisker (J.over U) J F
      ((PresheafOfModules.toPresheaf R.obj).map η)
  have : Presheaf.IsLocallySurjective (J.over U) (toAb.map (T.map η)) :=
    Presheaf.isLocallySurjective_whisker (J.over U) J F
      ((PresheafOfModules.toPresheaf R.obj).map η)
  let m : SheafOfModules.unit (R.over U) ⟶ M.over U := ⟨g ≫ T.map η⟩
  have hinj : Sheaf.IsLocallyInjective ((SheafOfModules.toSheaf _).map m) := by
    change Presheaf.IsLocallyInjective (J.over U) (toAb.map (g ≫ T.map η))
    exact (toAb.map_comp g (T.map η)).symm ▸
      (inferInstance : Presheaf.IsLocallyInjective (J.over U) (toAb.map g ≫ toAb.map (T.map η)))
  have hsurj : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf _).map m) := by
    change Presheaf.IsLocallySurjective (J.over U) (toAb.map (g ≫ T.map η))
    exact (toAb.map_comp g (T.map η)).symm ▸
      (inferInstance : Presheaf.IsLocallySurjective (J.over U) (toAb.map g ≫ toAb.map (T.map η)))
  have : IsIso ((SheafOfModules.toSheaf _).map m) :=
    (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨hinj, hsurj⟩
  have : IsIso m := isIso_of_reflects_iso m (SheafOfModules.toSheaf _)
  refine ⟨asIso m, ?_⟩
  let Z := op (Over.mk (𝟙 U))
  change (g ≫ T.map η).app Z (1 : Γ(Y, U)) = η.app (op U) s
  have heval : g.app Z (1 : Γ(Y, U)) = sOver.eval Z :=
    (PresheafOfModules.unitHomEquiv_apply_coe N g Z).symm.trans
      (congrArg (fun t : N.sections => t.eval Z) (N.unitHomEquiv.apply_symm_apply sOver))
  change η.app (op U) (g.app Z (1 : Γ(Y, U))) = η.app (op U) s
  rw [heval]
  apply congrArg (η.app (op U))
  change D.presheaf.map (𝟙 U).op s = s
  exact ConcreteCategory.congr_hom ((congrArg D.presheaf.map (op_id (X := U))).trans
    (D.presheaf.map_id (op U))) s

-- The frame on the over-site identifies the restricted module of differentials with the unit
-- sheaf by comparing their sections and scalar actions on every subopen of the chart.
private theorem chartDifferentialFrame (i : Fin 2) :
    let U := differentialChart k i
    let M := lineDifferentials (projection k 2)
    ∃ e : SheafOfModules.unit ((P).ringCatSheaf.over U) ≅ M.over U,
      e.hom.val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) =
        differentialOn (lineDifferentialDerivation (projection k 2)) U (chartParameter k i) := by
  intro U M
  let c := coefficientPresheaf (projection k 2)
  let D := lineDifferentialPresheaf (projection k 2)
  let s : D.obj (op U) := (derivation' c).d (chartParameter k i)
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen A _ (isHomogeneous_X k i) Nat.one_pos
  refine affineSheafificationFrame hU D s ?_
  intro f
  let V := (P).basicOpen f
  let a : V ⟶ U := homOfLE ((P).basicOpen_le f)
  obtain ⟨b, hb⟩ := chartDifferentialBasicFrame k i f
  have h : b 0 = D.map a.op s := hb.trans ((derivation' c).d_map a.op (chartParameter k i))
  change Function.Bijective (fun r : Γ(P, V) => r • (D.map a.op s : D.obj (op V)))
  rw [← h]
  exact basis_smul_bijective b

private theorem projectiveLine_differentialsLine :
    Vojta.IsLine (lineDifferentials (projection k 2)) := by
  intro x
  obtain ⟨i, hi⟩ := exists_mem_referenceChart k 2 x
  obtain ⟨e, _⟩ := chartDifferentialFrame k i
  exact ⟨differentialChart k i, hi, ⟨e.symm⟩⟩

private theorem line_locallyFreeOfRank_one {Y : Scheme.{0}} {M : Y.Modules}
    (hM : Vojta.IsLine M) : Vojta.IsLocallyFreeOfRank M 1 := by
  obtain ⟨coord⟩ := Vojta.Comparison.isLine_coords M hM
  intro x
  obtain ⟨U, hx, s, hs⟩ := Vojta.Comparison.isLine_frame M hM x
  refine ⟨U, hx, fun _ => s, fun y hy => ?_⟩
  let R := Y.presheaf.stalk y
  let : Module R (M.presheaf.stalk y : Type) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := Y.presheaf) (M := M.val) y
  let a := M.presheaf.germ U y hy s
  have h := hs y hy
  change Submodule.span R {a} = ⊤ at h
  have h' := congrArg (Submodule.map (coord y).toLinearMap) h
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.mpr (coord y).surjective] at h'
  have ha : IsUnit (coord y a) := Ideal.span_singleton_eq_top.mp h'
  obtain ⟨u, hu⟩ := ha
  let e : R ≃ₗ[R] (M.presheaf.stalk y : Type) :=
    (LinearEquiv.smulOfUnit u).trans (coord y).symm
  refine ⟨(Module.Basis.singleton (Fin 1) R).map e, fun j => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  apply (coord y).injective
  exact ((coord y).apply_symm_apply _).trans (by change (u : R) * 1 = coord y a; simpa using hu)

private theorem projectiveLine_differentialsCanonical :
    Vojta.Canonical (projection k 2) (lineDifferentials (projection k 2)) :=
  ⟨projectiveLine_differentialsLine k, 1, _, lineDifferentials_isKaehler _,
    line_locallyFreeOfRank_one (projectiveLine_differentialsLine k), exteriorPower_one _⟩

private noncomputable def differentialOverlap : (P).Opens := Proj.basicOpen A (X 0 * X 1)

private theorem differentialOverlap_le (i : Fin 2) :
    differentialOverlap k ≤ differentialChart k i := by
  change Proj.basicOpen A (X 0 * X 1) ≤ Proj.basicOpen A (X i)
  rw [Proj.basicOpen_mul]
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

private noncomputable def restrictedParameter (i : Fin 2) : Γ(P, differentialOverlap k) :=
  (P).presheaf.map (homOfLE (differentialOverlap_le k i)).op (chartParameter k i)

-- On the overlap the two chart restriction maps factor through the degree-zero localization
-- at the product of the coordinates, where the two fractions are reciprocals.
open HomogeneousLocalization in
private theorem restrictedParameter_mul :
    restrictedParameter k 0 * restrictedParameter k 1 = 1 := by
  let p : MvPolynomial (Fin 2) k := X 0 * X 1
  let hX (i : Fin 2) : (X i : MvPolynomial (Fin 2) k) ∈ A 1 := isHomogeneous_X k i
  let frac (i j : Fin 2) : Away A (X i) := chartLinearFraction k 2 i ⟨X j, hX j⟩
  let a₀ := awayMap A (hX 1) (rfl : p = X 0 * X 1)
  let a₁ := awayMap A (hX 0) (mul_comm _ _ : p = X 1 * X 0)
  have h₀ : restrictedParameter k 0 = Proj.awayToSection A p (a₀ (frac 0 1)) :=
    (ConcreteCategory.congr_hom (Proj.awayMap_awayToSection A (hX 1)
      (rfl : p = X 0 * X 1)) (frac 0 1)).symm
  have h₁ : restrictedParameter k 1 = Proj.awayToSection A p (a₁ (frac 1 0)) :=
    (ConcreteCategory.congr_hom (Proj.awayMap_awayToSection A (hX 0)
      (mul_comm _ _ : p = X 1 * X 0)) (frac 1 0)).symm
  have h : a₀ (frac 0 1) * a₁ (frac 1 0) = 1 := by
    apply val_injective
    let S := Localization.Away p
    let m : Submonoid.powers p := ⟨p, Submonoid.mem_powers _⟩
    have hf (i j : Fin 2) : frac i j = Away.mk A (hX i) 1 (X j) (by simpa using hX j) := by
      apply val_injective
      simp only [frac, chartLinearFraction, val_mk, Away.val_mk, pow_one]
    have h₀' : (a₀ (frac 0 1)).val = IsLocalization.mk' S (X 1 * X 1) m := by
      simp only [a₀, hf, awayMap_mk, Away.val_mk, Localization.mk_eq_mk', pow_one]
      rfl
    have h₁' : (a₁ (frac 1 0)).val = IsLocalization.mk' S (X 0 * X 0) m := by
      simp only [a₁, hf, awayMap_mk, Away.val_mk, Localization.mk_eq_mk', pow_one]
      rfl
    rw [val_mul, val_one, h₀', h₁', ← IsLocalization.mk'_mul]
    have hn : (X (1 : Fin 2) * X 1) * (X 0 * X 0) = ((m * m : Submonoid.powers p) :
        MvPolynomial (Fin 2) k) := by change _ = p * p; dsimp [p]; ac_rfl
    rw [hn, IsLocalization.mk'_self]
  rw [h₀, h₁]
  let e := (Proj.awayToSection A p).hom
  calc
    _ = e (a₀ (frac 0 1) * a₁ (frac 1 0)) := (e.map_mul _ _).symm
    _ = 1 := (congrArg e h).trans e.map_one

private noncomputable def chartDifferential (i : Fin 2) :
    Γ(lineDifferentials (projection k 2), differentialChart k i) :=
  differentialOn (lineDifferentialDerivation (projection k 2)) _ (chartParameter k i)

private theorem chartDifferential_transition :
    let D := lineDifferentials (projection k 2)
    D.presheaf.map (homOfLE (differentialOverlap_le k 1)).op (chartDifferential k 1) =
      -(restrictedParameter k 1 ^ 2) •
        D.presheaf.map (homOfLE (differentialOverlap_le k 0)).op (chartDifferential k 0) := by
  intro D
  let U := differentialOverlap k
  let d := lineDifferentialDerivation (projection k 2)
  have he (i : Fin 2) :
      D.presheaf.map (homOfLE (differentialOverlap_le k i)).op (chartDifferential k i) =
        differentialOn d U (restrictedParameter k i) :=
    (d.d_map (homOfLE (differentialOverlap_le k i)).op (chartParameter k i)).symm
  rw [he, he]
  exact differential_transition d U _ _ (restrictedParameter_mul k)

open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.Transcendence (LineBundle)
open Vojta.Comparison (Represents raw raw_coord raw_generates raw_regOn coord)

private theorem chartDifferential_generates (i : Fin 2) (x : P) (hx : x ∈ differentialChart k i) :
    Vojta.Generates _ (chartDifferential k i) x hx := by
  let U := differentialChart k i
  let M := lineDifferentials (projection k 2)
  let s := chartDifferential k i
  obtain ⟨e, he⟩ := chartDifferentialFrame k i
  change e.hom.val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U)) = s at he
  let : Module ((P).presheaf.stalk x) (M.presheaf.stalk x : Type) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := (P).presheaf) (M := M.val) x
  change Submodule.span ((P).presheaf.stalk x) {M.presheaf.germ U x hx s} = ⊤
  rw [LinearMap.span_singleton_eq_range, LinearMap.range_eq_top]
  intro t
  obtain ⟨V, hV, hxV, b, rfl⟩ := M.presheaf.exists_le_germ_eq t hx
  let V' := Over.mk (homOfLE hV)
  let f : V' ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hV)
  have : IsIso (e.hom.val.app (op V')) := by
    change IsIso (((SheafOfModules.forget _ ⋙ PresheafOfModules.evaluation _ _).map e.hom))
    infer_instance
  have hs : Function.Surjective (fun a : Γ(P, V) => e.hom.val.app (op V') a) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.val.app (op V'))).2
  obtain ⟨a, ha⟩ := hs b
  let z := M.presheaf.map (homOfLE hV).op s
  have hn := PresheafOfModules.naturality_apply e.hom.val f.op (1 : Γ(P, U))
  change e.hom.val.app (op V') ((P).presheaf.map (homOfLE hV).op 1) =
    M.presheaf.map (homOfLE hV).op (e.hom.val.app (op (Over.mk (𝟙 U))) (1 : Γ(P, U))) at hn
  have hn' : e.hom.val.app (op V') (1 : Γ(P, V)) = z := by simpa only [map_one, he] using hn
  have hb : b = a • z := by
    have h := (e.hom.val.app (op V')).hom.map_smul a (1 : Γ(P, V))
    let F : Γ(P, V) → Γ(M, V) := e.hom.val.app (op V')
    have H : F (a * 1) = a • F 1 := h
    have H₁ : F 1 = z := hn'
    have Ha : F a = b := ha
    have H' : F a = a • F 1 := (congrArg F (mul_one a)).symm.trans H
    exact Ha.symm.trans (H'.trans (congrArg (a • ·) H₁))
  refine ⟨(P).presheaf.germ V x hxV a, ?_⟩
  change (P).presheaf.germ V x hxV a • M.presheaf.germ U x hx s = M.presheaf.germ V x hxV b
  calc
    _ = (P).presheaf.germ V x hxV a • M.presheaf.germ V x hxV z :=
      congrArg ((P).presheaf.germ V x hxV a • ·)
        (M.presheaf.germ_res_apply (homOfLE hV) x hxV s).symm
    _ = M.presheaf.germ V x hxV (a • z) :=
      (PresheafOfModules.germ_smul (R := (P).presheaf) (M := M.val) x V hxV a z).symm
    _ = _ := congrArg (M.presheaf.germ V x hxV) hb.symm

private noncomputable def chartUnit (i : Fin 2) (r : Raw P)
    (hr : ∀ x ∈ differentialChart k i, IsUnit (r x)) : (Raw P)ˣ := by
  classical
  exact Units.mkOfMulEqOne
    (fun x => if hx : x ∈ differentialChart k i then r x else 1)
    (fun x => if hx : x ∈ differentialChart k i then ↑((hr x hx).unit⁻¹) else 1)
    (funext fun x => by
      change (if hx : x ∈ differentialChart k i then r x else 1) *
        (if hx : x ∈ differentialChart k i then ↑((hr x hx).unit⁻¹) else 1) = 1
      by_cases hx : x ∈ differentialChart k i
      · simpa only [dite_eq_left hx, ite_eq_left hx, IsUnit.unit_spec] using (hr x hx).unit.mul_inv
      · simp only [dite_eq_right hx, mul_one])

private theorem chartUnit_apply (i : Fin 2) (r : Raw P)
    (hr : ∀ x ∈ differentialChart k i, IsUnit (r x)) (x : P) (hx : x ∈ differentialChart k i) :
    (chartUnit k i r hr).val x = r x := by simp [chartUnit, hx]

private theorem chartUnit_regular (i : Fin 2) {L : Line P} (r : Raw P)
    (hr : ∀ x ∈ differentialChart k i, IsUnit (r x)) (h : L.RegOn (differentialChart k i) r) :
    L.RegOn (differentialChart k i) (chartUnit k i r hr).val := by
  intro x hx
  apply (h hx).congr
  filter_upwards [(differentialChart k i).isOpen.mem_nhds hx] with y hy
  exact (chartUnit_apply k i r hr y hy).symm

private theorem canonicalTransition_raw {L : Line P}
    (e : lineDifferentials (projection k 2) ≅ Vojta.Geometry.Bridge.sheaf L)
    (x : P) (hx₀ : x ∈ differentialChart k 0) (hx₁ : x ∈ differentialChart k 1) :
    let v := (P).presheaf.germ (differentialChart k 1) x hx₁ (chartParameter k 1)
    raw e (chartDifferential k 1) x = -(v ^ 2) * raw e (chartDifferential k 0) x := by
  intro v
  let M := lineDifferentials (projection k 2)
  have hx : x ∈ differentialOverlap k := by
    change x ∈ Proj.basicOpen A (X 0 * X 1)
    rw [Proj.basicOpen_mul]
    exact ⟨hx₀, hx₁⟩
  let a (i : Fin 2) : differentialOverlap k ⟶ differentialChart k i :=
    homOfLE (differentialOverlap_le k i)
  let G := M.presheaf.germ (differentialOverlap k) x hx
  have h (i : Fin 2) (hi : x ∈ differentialChart k i) :
      coord e x (G (M.presheaf.map (a i).op (chartDifferential k i))) =
        raw e (chartDifferential k i) x :=
    (congrArg (coord e x) (M.presheaf.germ_res_apply (a i) x hx (chartDifferential k i))).trans
      (raw_coord e _ x hi)
  have hv : (P).presheaf.germ (differentialOverlap k) x hx (restrictedParameter k 1) = v :=
    (P).presheaf.germ_res_apply (a 1) x hx (chartParameter k 1)
  rw [← h 1 hx₁, ← h 0 hx₀]
  have ht := congrArg (fun b => coord e x (G b)) (chartDifferential_transition k)
  refine ht.trans ?_
  have hsm := PresheafOfModules.germ_smul (R := (P).presheaf) (M := M.val) x
    (differentialOverlap k) hx (-(restrictedParameter k 1 ^ 2))
    (M.presheaf.map (a 0).op (chartDifferential k 0))
  refine (congrArg (coord e x) hsm).trans ?_
  let S := (P).presheaf.stalk x
  let F := coord e x
  let b := G (M.presheaf.map (a 0).op (chartDifferential k 0))
  let c : S := (P).presheaf.germ (differentialOverlap k) x hx (-(restrictedParameter k 1 ^ 2))
  have hc : c = -(v ^ 2) := by
    let j := ((P).presheaf.germ (differentialOverlap k) x hx).hom
    exact (j.map_neg _).trans (congrArg Neg.neg ((j.map_pow _ _).trans (congrArg (· ^ 2) hv)))
  exact (F.map_smul c b).trans (congrArg (· * F b) hc)

private theorem canonical_representation :
    Represents (referenceO1 k 2 ^ (-2 : ℤ)) (lineDifferentials (projection k 2)) := by
  classical
  let B := referenceO1 k 2
  obtain ⟨L, ⟨e⟩⟩ := Vojta.Comparison.isLine_iff_exists_representation.mp
    (projectiveLine_differentialsLine k)
  let d (i : Fin 2) := raw e (chartDifferential k i)
  let r (i : Fin 2) := referenceRawCoord k 2 i
  let hd (i : Fin 2) (x : P) (hx : x ∈ differentialChart k i) : IsUnit (d i x) :=
    (raw_generates e _ x hx).mp (chartDifferential_generates k i x hx)
  let hr (i : Fin 2) (x : P) (hx : x ∈ differentialChart k i) : IsUnit (r i x) :=
    (referenceRawCoord_isUnit k 2 i x).mpr hx
  let D (i : Fin 2) := chartUnit k i (d i) (hd i)
  let R (i : Fin 2) := chartUnit k i (r i) (hr i)
  let a (i : Fin 2) := D i * R i ^ (2 : ℕ)
  let u₀ := a 0
  let u₁ := -(a 1)
  have hu₁ : u₁.val = -(a 1).val := Units.val_neg _
  have hreg (i : Fin 2) : (L / B ^ (-2 : ℤ)).RegOn (differentialChart k i) (a i).val := by
    have hd' : L.RegOn (differentialChart k i) (D i).val :=
      chartUnit_regular k i _ _ (raw_regOn e _)
    have hr' : B.RegOn (differentialChart k i) (R i).val :=
      chartUnit_regular k i _ _ (fun _ _ => referenceRawCoord_reg k 2 i _)
    have h := hd'.mul (hr'.zpow (2 : ℤ))
    have hB : L / B ^ (-2 : ℤ) = L * B ^ (2 : ℤ) := by
      rw [div_eq_mul_inv, ← zpow_neg, neg_neg]
    rw [hB]
    exact h
  have hreg₁ : (L / B ^ (-2 : ℤ)).RegOn (differentialChart k 1) u₁.val := by
    intro x hx
    exact hu₁.symm ▸ (hreg 1 hx).neg
  have heq (x : P) (hx₀ : x ∈ differentialChart k 0) (hx₁ : x ∈ differentialChart k 1) :
      u₀.val x = u₁.val x := by
    have hD := canonicalTransition_raw k e x hx₀ hx₁
    have hR := referenceRawCoord_mul_germ k 2 1 0 x hx₁
    change r 1 x * (P).presheaf.germ (differentialChart k 1) x hx₁ (chartParameter k 1) =
      r 0 x at hR
    change d 1 x = -((P).presheaf.germ (differentialChart k 1) x hx₁
      (chartParameter k 1) ^ 2) * d 0 x at hD
    have ha (i : Fin 2) (hi : x ∈ differentialChart k i) :
        (a i).val x = d i x * r i x ^ 2 := by
      change (D i).val x * ((R i) ^ (2 : ℕ)).val x = _
      rw [Units.val_pow_eq_pow_val, Pi.pow_apply, chartUnit_apply k i _ _ x hi,
        chartUnit_apply k i _ _ x hi]
    calc
      _ = (a 0).val x := rfl
      _ = -(a 1).val x := by rw [ha 0 hx₀, ha 1 hx₁, hD, ← hR]; ring
      _ = _ := congrFun hu₁.symm x
  let u : (Raw P)ˣ := Units.mkOfMulEqOne
    (fun x => if x ∈ differentialChart k 0 then u₀.val x else u₁.val x)
    (fun x => if x ∈ differentialChart k 0 then (u₀⁻¹).val x else (u₁⁻¹).val x)
    (funext fun x => by
      change (if x ∈ differentialChart k 0 then u₀.val x else u₁.val x) *
        (if x ∈ differentialChart k 0 then (u₀⁻¹).val x else (u₁⁻¹).val x) = 1
      split_ifs <;> simp [← Pi.mul_apply, Units.mul_inv])
  have hu : (L / B ^ (-2 : ℤ)).Reg u.val := by
    intro x
    by_cases hx : x ∈ differentialChart k 0
    · apply (hreg 0 hx).congr
      filter_upwards [(differentialChart k 0).isOpen.mem_nhds hx] with y hy
      change u₀.val y = (if y ∈ differentialChart k 0 then u₀.val y else u₁.val y)
      exact (ite_eq_left (show y ∈ differentialChart k 0 from hy)).symm
    · have hx₁ : x ∈ differentialChart k 1 := by
        obtain ⟨i, h⟩ := exists_mem_referenceChart k 2 x
        fin_cases i
        · exact (hx h).elim
        · exact h
      apply (hreg₁ hx₁).congr
      filter_upwards [(differentialChart k 1).isOpen.mem_nhds hx₁] with y hy
      change u₁.val y = (if y ∈ differentialChart k 0 then u₀.val y else u₁.val y)
      split_ifs with h
      · exact (heq y h hy).symm
      · rfl
  exact Represents.congr (show Represents L _ from ⟨e⟩)
    (LineBundle.Isomorphic.symm
      (⟨u, LineBundle.principal_mul_eq_iff.mpr hu⟩ : (B ^ (-2 : ℤ)).Isomorphic L))

private theorem referenceTwist_degree [IsAlgClosed k] (n : ℤ) :
    Vojta.degree (Vojta.Geometry.Bridge.sheaf (referenceO1 k 2 ^ n)) = n := by
  let : IsIntegral P := polynomial_proj_isIntegral k (Fin 2)
  let π := projection k 2
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π :=
    (Vojta.Comparison.projective_iff π).mp (model_projective k 2)
  obtain ⟨p, hp, he⟩ := projectiveLine_reference_point k
  obtain ⟨H, hH⟩ := (reference_line k 2 (by decide)).2.1
  obtain ⟨e⟩ := reference_represents (k := k) (n := 2) (by decide) hH
  have hd : Vojta.degree (Vojta.Geometry.Bridge.sheaf (referenceO1 k 2)) = 1 :=
    (Vojta.Comparison.degree_iso e).symm.trans (projectiveLine_degree_of_point k p hp (he ▸ hH))
  have h := Vojta.Geometry.Numerical.degree_eq_mul (projectiveLine_dim k)
    (Vojta.Geometry.Numerical.numClass_zpow π (referenceO1 k 2) n)
  exact h.trans (by rw [hd, mul_one])

private theorem projectiveLine_logRepresentation [CharZero k] [IsAlgClosed k]
    (D : Finset P) (hD : ∀ x ∈ D, IsClosed {x}) :
    let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (D : Set P))
    Represents (referenceO1 k 2 ^ ((D.card : ℤ) - 2))
      (Vojta.logCanonicalBundle (projection k 2) I) := by
  intro I
  let : IsIntegral P := polynomial_proj_isIntegral k (Fin 2)
  let B := referenceO1 k 2
  let π := projection k 2
  let K := lineDifferentials π
  obtain ⟨H, hH⟩ := (reference_line k 2 (by decide)).2.1
  let M := Vojta.tensorPow H D.card
  have hM : Vojta.LineOf I M := marking_line k D hD H hH
  have h : Vojta.IsLogCanonicalBundle π I (Vojta.tensor K M) :=
    ⟨K, M, projectiveLine_differentialsCanonical k, hM, ⟨Iso.refl _⟩⟩
  obtain ⟨e⟩ := Vojta.Geometry.logCanonical_chosen h
  have hB := (reference_represents (k := k) (n := 2) (by decide) hH).pow D.card
  have eq : B ^ (-2 : ℤ) * B ^ D.card = B ^ ((D.card : ℤ) - 2) := by
    rw [← zpow_natCast B D.card, ← zpow_add, add_comm, sub_eq_add_neg]
  exact eq ▸ ((canonical_representation k).mul hB).trans e

end ChartDifferentials

/-- The bigness and slope tests on a projective line marked by distinct closed points. -/
public theorem line_test (k : Type) [Field k] [CharZero k]
    [IsAlgClosed k] (D : Finset (Proj (homogeneousSubmodule (Fin 2) k)))
    (hD : ∀ x ∈ D, IsClosed {x}) (H : (Proj (homogeneousSubmodule (Fin 2) k)).Modules)
    (hH : Vojta.IsLine H) (_hm : 0 < Vojta.degree H) :
    let I := Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.closure (D : Set _))
    let A := Vojta.logCanonicalBundle (projection k 2) I
    (Vojta.Big (projection k 2) A ↔ 2 < D.card) ∧
      Vojta.slopes A H = {t : ℝ | 0 ≤ t ∧ t * Vojta.degree H ≤ (D.card : ℝ) - 2} := by
  intro I A
  let X := Proj (homogeneousSubmodule (Fin 2) k)
  let π := projection k 2
  let B := referenceO1 k 2
  let d : ℤ := (D.card : ℤ) - 2
  let : IsIntegral X := polynomial_proj_isIntegral k (Fin 2)
  let : AbcDConjecture.AlgebraicGeometry.IsProjective π :=
    (Vojta.Comparison.projective_iff π).mp (model_projective k 2)
  let : IsProper π := projection_isProper k 2
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have rep : Vojta.Comparison.Represents (B ^ d) A := projectiveLine_logRepresentation k D hD
  constructor
  · rw [rep.big_iff π]
    have hb : Vojta.Geometry.Big B := by
      obtain ⟨H₀, hH₀⟩ := (reference_line k 2 (by decide)).2.1
      exact ((reference_represents (k := k) (n := 2) (by decide) hH₀).ample_iff.mp
        ((reference_line k 2 (by decide)).2.2 H₀ hH₀)).big
    have hpow (a : ℤ) (ha : 0 < a) : Vojta.Geometry.Big (B ^ a) := by
      have hcast := Int.toNat_of_nonneg ha.le
      rw [← hcast, zpow_natCast]
      exact hb.pow (by omega)
    have hnontrivial : Nontrivial X := by
      by_contra! h
      let : Subsingleton X := h
      have hn : Order.krullDim X ≤ 0 := Order.krullDim_nonpos_of_subsingleton
      rw [← dim_eq_points X, projectiveLine_dim k] at hn
      exact (not_le_of_gt zero_lt_one) hn
    have hone := Vojta.Geometry.not_big_one π
    have hd : 0 < d ↔ 2 < D.card := by dsimp [d]; omega
    refine ⟨fun h ↦ hd.mp ?_, fun h ↦ hpow d (hd.mpr h)⟩
    by_contra! hd₀
    rcases hd₀.lt_or_eq with hneg | hz
    · have hi : (B ^ d) = (B ^ (-d))⁻¹ := by rw [← zpow_neg, neg_neg]
      rw [hi] at h
      have h' := h.mul (hpow (-d) (neg_pos.mpr hneg))
      rw [inv_mul_cancel] at h'
      exact hone h'
    · exact hone (by simpa only [hz, zpow_zero] using h)
  · obtain ⟨p, hp, M, hM⟩ := (marked_line_resolution k).2.2
    have hdegM : Vojta.degree M = 1 := (marked_line_resolution k).2.1 p hp M hM
    have hposM : 0 < Vojta.degree M := by rw [hdegM]; decide
    have hdegA : Vojta.degree A = d := by
      obtain ⟨e⟩ := rep
      exact (Vojta.Comparison.degree_iso e).trans (referenceTwist_degree k d)
    rw [slopes_eq_of_curve (projectiveLine_dim k) (Vojta.Geometry.numericalFacts π)
      (Vojta.Comparison.lineFacts X) (Vojta.Comparison.effectiveCartier_of_lineOf hM)
      hM hposM rep.line hH, hdegA]
    simp only [d, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]

end AbcDConjecture.Threshold
