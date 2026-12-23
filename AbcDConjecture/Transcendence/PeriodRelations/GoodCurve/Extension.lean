/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
import AbcDConjecture.Transcendence.Geo.Point.Density
import AbcDConjecture.Transcendence.Geo.Proj.Projective
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Transcendence.Geo.Smooth.Regular
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# Geometry: extending maps and quasi-projectivity of smooth curves

For good reduction of path objects (P7).
-/

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace AbcDConjecture.Transcendence.PeriodRelations.GoodCurve

open AbcDConjecture.AlgebraicGeometry

section Extend

variable {X Y S : Scheme.{0}} [IsIntegral X] (a : X ⟶ S) (b : Y ⟶ S) [IsProper b]

private lemma domain (f : Scheme.PartialMap X Y)
    (comm : f.hom ≫ b = f.domain.ι ≫ a)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.toRationalMap.domain := by
  let r : X.presheaf.stalk x ⟶ X.functionField :=
    X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)
  have h : f.fromFunctionField ≫ b = Spec.map r ≫ X.fromSpecStalk x ≫ a := by
    unfold Scheme.PartialMap.fromFunctionField Scheme.PartialMap.fromSpecStalkOfMem
    rw [Category.assoc, comm, Scheme.Opens.fromSpecStalkOfMem_ι_assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  let sq : ValuativeCommSq b := by
    refine {
      R := X.presheaf.stalk x
      commRing := inferInstanceAs (CommRing (X.presheaf.stalk x))
      domain := inferInstanceAs (IsDomain (X.presheaf.stalk x))
      valuationRing := inferInstanceAs (ValuationRing (X.presheaf.stalk x))
      K := X.functionField
      field := inferInstanceAs (Field X.functionField)
      algebra := inferInstanceAs (Algebra (X.presheaf.stalk x) X.functionField)
      isFractionRing := inferInstanceAs (IsFractionRing (X.presheaf.stalk x) X.functionField)
      i₁ := f.fromFunctionField
      i₂ := X.fromSpecStalk x ≫ a
      commSq := ⟨?_⟩ }
    change f.fromFunctionField ≫ b = Spec.map r ≫ X.fromSpecStalk x ≫ a
    exact h
  have hb : IsProper b := inferInstance
  rw [IsProper.eq_valuativeCriterion] at hb
  obtain ⟨⟨φ, hl, hr⟩⟩ := (ValuativeCriterion.existence hb.1.1.1 sq).exists_lift
  change Spec.map r ≫ φ = f.fromFunctionField at hl
  change φ ≫ b = X.fromSpecStalk x ≫ a at hr
  rw [Scheme.RationalMap.mem_domain]
  obtain ⟨U,hx,g,h,-⟩ := spread_out_of_isGermInjective' a b φ hr
  have hd : Dense (U : Set X) := U.isOpen.dense ⟨x,hx⟩
  refine ⟨⟨U,hd,g⟩,hx,Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  have hy : genericPoint X ∈ U := by
    exact ((genericPoint_spec X).specializes (y := x) trivial).mem_open U.isOpen hx
  change U.fromSpecStalkOfMem _ hy ≫ g = f.fromFunctionField
  rw [← hl, h, ← Category.assoc]
  congr 1
  rw [← cancel_mono U.ι, Category.assoc, U.fromSpecStalkOfMem_ι,
    U.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

private lemma extend_aux [S.IsSeparated]
    (v : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (f : Scheme.PartialMap X Y) (comm : f.hom ≫ b = f.domain.ι ≫ a) :
    ∃ g : X ⟶ Y, f.domain.ι ≫ g = f.hom := by
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from b]; infer_instance⟩
  let F := f.toRationalMap.toPartialMap
  have hd : F.domain = ⊤ := top_unique fun x _ => @domain _ _ _ _ a b _ f comm x (v x)
  have : IsIso F.domain.ι := by rw [hd, ← Scheme.topIso_hom]; infer_instance
  refine ⟨inv F.domain.ι ≫ F.hom, ?_⟩
  have le : f.domain ≤ F.domain := f.le_domain_toRationalMap
  rw [← X.homOfLE_ι le, Category.assoc, IsIso.hom_inv_id_assoc]
  exact f.toPartialMap_toRationalMap_restrict

private lemma extend_aux' [S.IsSeparated]
    (v : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (f : U ⟶ Y) (comm : f ≫ b = j ≫ a) :
    ∃ g : X ⟶ Y, j ≫ g = f ∧ g ≫ b = a := by
  obtain ⟨g,h⟩ := extend_aux a b v
    ⟨j.opensRange,j.denseRange,j.isoOpensRange.inv ≫ f⟩ (by
      dsimp only
      rw [← cancel_epi j.isoOpensRange.hom, Category.assoc, Iso.hom_inv_id_assoc,
        comm, Scheme.Hom.isoOpensRange_hom_ι_assoc])
  change j.opensRange.ι ≫ g = j.isoOpensRange.inv ≫ f at h
  have hg : j ≫ g = f := by
    rw [← j.isoOpensRange_hom_ι, Category.assoc, h, Iso.hom_inv_id_assoc]
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  refine ⟨g, hg, AbcDConjecture.AlgebraicGeometry.IsSchemeTheoreticallyDominant.ext
    (terminal.from S) (by ext) j ?_⟩
  rw [← Category.assoc, hg, comm]

end Extend

variable {X Y : Scheme.{0}} {k : Type} [Field k]

/-- The local rings of a smooth curve over a field are valuation rings. -/
public theorem valuation_stalk (a : X ⟶ Spec (.of k)) [d : SmoothOfRelativeDimension 1 a]
    (x : X) [IsDomain (X.presheaf.stalk x)] : ValuationRing (X.presheaf.stalk x) := by
  obtain ⟨_, dim⟩ :=
    AbcDConjecture.AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp d
  have := AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isRegularLocalRing a x
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (X.presheaf.stalk x)).out 6 2).mp
  change AbcDConjecture.IsLocalRing.embeddingDim (X.presheaf.stalk x) ≤ 1
  rw [← Nat.cast_le (α := ℕ∞), ← AbcDConjecture.AlgebraicGeometry.Scheme.coheight_of_regular x,
    ← dim x, AbcDConjecture.AlgebraicGeometry.Scheme.Hom.rdim_eq]
  exact le_add_self

/-- Extending across missing points of the source. -/
public theorem extend (a : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 a]
    [ConnectedSpace X] (b : Y ⟶ Spec (.of k)) [IsProper b]
    {U : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] [IsDominant j]
    (f : U ⟶ Y) (comm : f ≫ b = j ≫ a) :
    ∃ g : X ⟶ Y, j ≫ g = f ∧ g ≫ b = a := by
  have := SmoothOfRelativeDimension.smooth 1 a
  have := AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isIntegral_of_smooth a
  exact extend_aux' a b (fun x =>
    have := AbcDConjecture.AlgebraicGeometry.Scheme.Hom.isDomain_os a x
    valuation_stalk a x) j f comm

end AbcDConjecture.Transcendence.PeriodRelations.GoodCurve
