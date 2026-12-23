/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import AbcDConjecture.Vojta.Geometry.Scheme.Image
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import AbcDConjecture.Transcendence.Groups.Affine.Incidence
import AbcDConjecture.Transcendence.Geo.Point.Local

/-!
# Geometric integrality and dense rational points

For an integral scheme in characteristic zero, geometric integrality follows if scalars are
relatively algebraically closed in the function field. Density of rational points gives this
condition: specialize an algebraic rational function at a point where it is regular to obtain
a ground-field root of its minimum polynomial.
-/

public section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace AbcDConjecture.Vojta.Geometry

variable {X Y : Scheme.{0}} {K : Type} [Field K]

lemma geom_integral_of_dominant (π : Y ⟶ Spec (.of K)) (f : X ⟶ Y) [QuasiCompact f]
    [IsDominant f] [_root_.AlgebraicGeometry.IsReduced Y] (h : GeometricallyIntegral (f ≫ π)) :
    GeometricallyIntegral π := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  exact geomIntegral_of_schemeDominant f π h

lemma geom_integral_of_regular {F : Type} [Field F] [Algebra K F] [CharZero K]
    (h : ∀ x : F, IsAlgebraic K x → ∃ k, algebraMap K F k = x) :
    GeometricallyIntegral (Spec.algebraMap K F) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro E _ _ Y _ _ hp
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsDomain (F ⊗[K] E) := Transcendence.Groups.tensor_domain_of_regular h
  let e := hp.isoPullback ≪≫ pullbackSpecIso K F E
  have : Nonempty Y := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

variable [IsIntegral X]

lemma geom_integral_of_function (π : X ⟶ Spec (.of K)) [CharZero K]
    (h : letI := (spFn π).toAlgebra
         ∀ x : X.functionField, IsAlgebraic K x → ∃ k, spFn π k = x) :
    GeometricallyIntegral π := by
  apply geom_integral_of_dominant _ (X.fromSpecStalk (genericPoint X))
  let := (spFn π).toAlgebra
  change GeometricallyIntegral (X.fromSpecStalk (genericPoint X) ≫ π)
  rw [← Spec.map_preimage (X.fromSpecStalk (genericPoint X) ≫ π)]
  exact geom_integral_of_regular h

lemma geom_integral_of_closed (π : X ⟶ Spec (.of K)) [CharZero K] [IsAlgClosed K] :
    GeometricallyIntegral π := by
  let := (spFn π).toAlgebra
  refine geom_integral_of_function π (fun x hx => ?_)
  have h := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure K X.functionField)] at h
  exact IntermediateField.mem_bot.mp h

open AbcDConjecture.AlgebraicGeometry.Scheme

lemma regular_of_dense (π : X ⟶ Spec (.of K))
    (h : Dense {z : X | ∃ x : Spec (.of K) ⟶ X, x ≫ π = 𝟙 _ ∧ z ∈ Set.range x}) :
    letI := (spFn π).toAlgebra
    ∀ a : X.functionField, IsAlgebraic K a → ∃ k, spFn π k = a := by
  let := (spFn π).toAlgebra
  intro a ha
  obtain ⟨s, hs, he⟩ := X.exists_regAt (x := genericPoint X) a
  obtain ⟨_, ho, x, hx, b, rfl⟩ := mem_closure_iff_nhds.mp (h _) _ hs.eventually
  let p : pt X K := ⟨x⟩
  let z := p.support
  have hz : X.RegAt z s := (show x b = z from congrArg x (Subsingleton.elim ..)) ▸ ho
  let := (spOs π z).toAlgebra
  let f : X.presheaf.stalk z →ₐ[K] X.functionField := ⟨_, toFn_spOs π z⟩
  have hf : Function.Injective f := toFn_injective X z
  have hs : f (s z) = a := hz.toFn.trans he
  let g : X.presheaf.stalk z →ₐ[K] K := ⟨p.evalOs, fun k => by
    have he : (p.evalOs.comp (spOs π z)) = RingHom.id K := by
      change (Spec.preimage (X.fromSpecStalk z ≫ π) ≫ CommRingCat.ofHom p.evalOs).hom =
        CommRingCat.Hom.hom (𝟙 (CommRingCat.of K))
      apply congrArg CommRingCat.Hom.hom
      apply Spec.map_injective
      exact (Spec.map_comp (Spec.preimage (X.fromSpecStalk z ≫ π))
        (CommRingCat.ofHom p.evalOs)).trans <| by
        rw [Spec.map_preimage, ← Category.assoc]
        exact ((Scheme.Spec_stalkClosedPointTo_fromSpecStalk x =≫ π).trans hx).trans
          (Spec.map_id _).symm
    exact DFunLike.congr_fun he k⟩
  let k := g (s z)
  refine ⟨k, ?_⟩
  have h0 : Polynomial.aeval (s z) (minpoly K a) = 0 := by
    apply hf
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hs, minpoly.aeval]
  have hk : Polynomial.aeval k (minpoly K a) = 0 := by
    rw [show k = g _ from rfl, Polynomial.aeval_algHom_apply, h0, map_zero]
  have eq := (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible ha.isIntegral)
    hk (minpoly.monic ha.isIntegral)).trans (minpoly.eq_X_sub_C _ k)
  have ha := minpoly.aeval K a
  rw [eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at ha
  exact ha.symm

lemma geom_integral_of_dense (π : X ⟶ Spec (.of K)) [CharZero K]
    (h : Dense {z : X | ∃ x : Spec (.of K) ⟶ X, x ≫ π = 𝟙 _ ∧ z ∈ Set.range x}) :
    GeometricallyIntegral π :=
  geom_integral_of_function π (regular_of_dense π h)

end AbcDConjecture.Vojta.Geometry
