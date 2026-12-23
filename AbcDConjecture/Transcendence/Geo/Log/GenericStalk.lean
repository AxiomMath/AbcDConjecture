/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.DVRPole
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.Sober

/-!
# Generization and poles at scheme stalks

Localizing a scheme stalk at a prime ideal gives the stalk at a generization.
On an integral scheme, the generization maps inject into the function field.
At a Noetherian normal stalk, membership in the image of this injection can be
checked at the discrete valuation rings among its generizations.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry.Scheme

universe u
variable (X : Scheme.{u}) {x y : X}

/-- A prime of the stalk at `x` corresponds to a generization whose stalk
is the localization at that prime. -/
lemma exists_stalkSpecializes_atPrime (P : Ideal (X.presheaf.stalk x)) [P.IsPrime] :
    ∃ (y : X) (h : y ⤳ x), letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
      IsLocalization.AtPrime (X.presheaf.stalk y) P := by
  let A := Localization.AtPrime P
  let j : X.presheaf.stalk x ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) A)
  let w := Spec.map j ≫ X.fromSpecStalk x
  let y := w (IsLocalRing.closedPoint A)
  have h : y ⤳ x := by
    rw [← AlgebraicGeometry.Scheme.fromSpecStalk_closedPoint (x := x)]
    exact (IsLocalRing.specializes_closedPoint _).map (X.fromSpecStalk x).continuous
  let g := X.presheaf.stalkSpecializes h
  let e : X.presheaf.stalk y ⟶ CommRingCat.of A := AlgebraicGeometry.Scheme.stalkClosedPointTo w
  have hw : Spec.map e ≫ X.fromSpecStalk y = w :=
    AlgebraicGeometry.Scheme.Spec_stalkClosedPointTo_fromSpecStalk w
  have hg : Spec.map g ≫ X.fromSpecStalk x = X.fromSpecStalk y :=
    AlgebraicGeometry.Scheme.SpecMap_stalkSpecializes_fromSpecStalk h
  have he : g ≫ e = j := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, hg, hw]
  have e_g (r : X.presheaf.stalk x) : e.hom (g.hom r) = j.hom r := by
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) r
  have hu (r : P.primeCompl) : IsUnit (g.hom r) := by
    have : IsLocalHom e.hom := AlgebraicGeometry.Scheme.isLocalHom_stalkClosedPointTo' w
    rw [← isUnit_map_iff e.hom, e_g]
    exact IsLocalization.map_units A r
  let k : CommRingCat.of A ⟶ X.presheaf.stalk y :=
    CommRingCat.ofHom (IsLocalization.lift (S := A) hu)
  have hk : j ≫ k = g := CommRingCat.hom_ext (RingHom.ext (IsLocalization.lift_eq hu))
  have hek : e ≫ k = 𝟙 _ := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk y)).mp
    rw [Spec.map_comp, Category.assoc, hw, Spec.map_id, Category.id_comp]
    dsimp only [w]
    rw [← Category.assoc, ← Spec.map_comp, hk, hg]
  have hke : Function.LeftInverse k.hom e.hom :=
    fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hek) r
  refine ⟨y, h, ?_⟩
  let := g.hom.toAlgebra
  refine ⟨hu, fun r => ?_, fun {a b} hab => IsLocalization.exists_of_eq (S := A) ?_⟩
  · obtain ⟨p, hp⟩ := IsLocalization.surj P.primeCompl (e.hom r)
    refine ⟨p, hke.injective ?_⟩
    change e.hom (r * g.hom p.2) = e.hom (g.hom p.1)
    rw [map_mul, e_g, e_g]
    exact hp
  · exact (e_g a).symm.trans ((congrArg e.hom hab).trans (e_g b))

/-- The generic point of an irreducible scheme generizes every point. -/
lemma genericSpecializes [IrreducibleSpace X] (x : X) : genericPoint X ⤳ x :=
  (genericPoint_spec X).specializes trivial

variable [IsIntegral X]

/-- Generization maps on the stalks of an integral scheme are injective. -/
lemma stalkSpecializes_injective (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  intro a b e
  apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  change (X.presheaf.stalkSpecializes (genericSpecializes X x)).hom a =
    (X.presheaf.stalkSpecializes (genericSpecializes X x)).hom b
  rw [← X.presheaf.stalkSpecializes_comp_apply (genericSpecializes X y) h a,
    ← X.presheaf.stalkSpecializes_comp_apply (genericSpecializes X y) h b, e]

/-- A pole in the function field at `x` entails a pole at a DVR generizing `x`. -/
lemma generic_of_dvr (f : X.functionField) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)]
    (hf : ∀ y, y ⤳ x → IsDiscreteValuationRing (X.presheaf.stalk y) →
      f ∈ Set.range (algebraMap (X.presheaf.stalk y) X.functionField)) :
    f ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField) := by
  by_contra hm
  obtain ⟨P, hP, hann, hdvr⟩ := Transcendence.exists_dvr_pole (R := X.presheaf.stalk x) f hm
  obtain ⟨y, h, hg⟩ := exists_stalkSpecializes_atPrime X P
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk y) P := hg
  obtain ⟨t, ht⟩ := hf y h (hdvr (X.presheaf.stalk y))
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj P.primeCompl t
  refine s.2 (hann s ⟨a, ?_⟩)
  rw [Algebra.smul_def, ← ht]
  have hj (b : X.presheaf.stalk x) :
      algebraMap (X.presheaf.stalk x) X.functionField b =
        algebraMap (X.presheaf.stalk y) X.functionField
          ((X.presheaf.stalkSpecializes h).hom b) :=
    (X.presheaf.stalkSpecializes_comp_apply (genericSpecializes X y) h b).symm
  rw [hj, hj, mul_comm, ← map_mul]
  exact congrArg (algebraMap (X.presheaf.stalk y) X.functionField) e.symm

end AbcDConjecture.AlgebraicGeometry.Scheme
