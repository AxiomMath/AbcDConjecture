/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Places.Valuation
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import AbcDConjecture.Vojta.Unbounded.Four.FunctionField.Orders
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Order.KrullDimension
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sober
import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Centers of the normalized places of a proper curve -/

public section

namespace AbcDConjecture.Plane

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Vojta.Unbounded.Four

variable {K : Type} [Field K] {V : Scheme.{0}} [IsIntegral V]

/-- The structural ring map from the ground field to the stalk at a point. -/
noncomputable abbrev curveStalkBaseHom (π : V ⟶ Spec (.of K)) (p : V) :
    CommRingCat.of K ⟶ V.presheaf.stalk p :=
  (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.presheaf.germ ⊤ p trivial

lemma curveStalkBaseHom_comp (π : V ⟶ Spec (.of K)) (p : V) :
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    curveStalkBaseHom π p ≫ CommRingCat.ofHom (algebraMap (V.presheaf.stalk p) V.functionField) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤ := by
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, Opens.mem_top _⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  let s := π.appTop ((Scheme.ΓSpecIso (.of K)).inv a)
  change algebraMap (V.presheaf.stalk p) V.functionField
    (V.presheaf.germ ⊤ p (Opens.mem_top p) s) = V.germToFunctionField ⊤ s
  exact V.algebraMap_germ_eq_germToFunctionField (Opens.mem_top p) s

omit [IsIntegral V] in
private lemma fromSpecStalk_comp_base (π : V ⟶ Spec (.of K)) (p : V) :
    V.fromSpecStalk p ≫ π = Spec.map (curveStalkBaseHom π p) := by
  rw [← cancel_mono (Spec (.of K)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.fromSpecStalk_toSpecΓ_assoc]
  simp only [curveStalkBaseHom, Spec.map_comp, Category.assoc,
    SpecMap_ΓSpecIso_inv_toSpecΓ, Category.comp_id]

private lemma fromSpecStalk_comp_generic (p : V) :
    Spec.map (CommRingCat.ofHom (algebraMap (V.presheaf.stalk p) V.functionField)) ≫
      V.fromSpecStalk p = V.fromSpecStalk (genericPoint V) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V).specializes trivial)

lemma curve_isClosed_of_ne_generic (hdim : topologicalKrullDim V = 1) {p : V}
    (hp : p ≠ genericPoint V) : IsClosed ({p} : Set V) := by
  let : OrderTop (IrreducibleCloseds V) := {
    top := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ V, isClosed_univ⟩
    le_top _ := Set.subset_univ _ }
  let Z : IrreducibleCloseds V := ⟨closure {p}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hZ : Z ≠ ⊤ := by
    intro h
    apply hp
    symm
    apply (genericPoint_spec V).eq
    exact isGenericPoint_def.mpr (congrArg (fun s : IrreducibleCloseds V ↦ (s : Set V)) h)
  have hmin := (Order.krullDim_le_one_iff_forall_isMin.mp hdim.le) Z hZ
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun q hq ↦ ?_) subset_closure
  let W : IrreducibleCloseds V := ⟨closure {q}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hle : W ≤ Z := closure_minimal (Set.singleton_subset_iff.mpr hq) isClosed_closure
  have h' : p ∈ (W : Set V) := hmin hle (subset_closure (Set.mem_singleton p))
  exact Set.mem_singleton_iff.mpr ((specializes_iff_mem_closure.mpr h').antisymm
    (specializes_iff_mem_closure.mpr hq)).eq

/-- A proper integral curve whose closed stalks are discrete valuation rings has exactly one
center for every normalized place, and the local ring at that center is the valuation ring. -/
lemma place_has_unique_center (π : V ⟶ Spec (.of K)) [IsProper π]
    (hdim : topologicalKrullDim V = 1)
    (hDVR : ∀ p : V, IsClosed ({p} : Set V) → IsDiscreteValuationRing (V.presheaf.stalk p)) :
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
    ∀ P : Place K V.functionField,
      ∃! p : {p : V // IsClosed ({p} : Set V)},
        ∀ x : V.functionField,
          P.Reg x ↔ x ∈ Set.range (algebraMap (V.presheaf.stalk p.1) V.functionField) := by
  intro P
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let : Algebra K V.functionField :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
  let F := V.functionField
  let A := P.valSub
  let i : CommRingCat.of A ⟶ F := CommRingCat.ofHom (algebraMap A F)
  let k : CommRingCat.of K ⟶ CommRingCat.of A := CommRingCat.ofHom <|
    (algebraMap K F).codRestrict A.toSubring fun c ↦
      (P.mem_valSub).mpr (P.ord_algebraMap c).ge
  have hk : k ≫ i = curveStalkBaseHom π (genericPoint V) := rfl
  let S : ValuativeCommSq π := {
    R := A
    K := F
    i₁ := V.fromSpecStalk (genericPoint V)
    i₂ := Spec.map k
    commSq := ⟨by
      change V.fromSpecStalk (genericPoint V) ≫ π = Spec.map i ≫ Spec.map k
      rw [fromSpecStalk_comp_base, ← hk, Spec.map_comp]⟩ }
  have hVC : ValuativeCriterion π := by
    have hp : IsProper π := inferInstance
    rw [IsProper.eq_valuativeCriterion] at hp
    exact hp.1.1.1
  let : Unique S.commSq.LiftStruct := (hVC S).some
  let L : S.commSq.LiftStruct := default
  let p : V := L.l (closedPoint A)
  let f : V.presheaf.stalk p ⟶ CommRingCat.of A := Scheme.stalkClosedPointTo L.l
  have hfi : f ≫ i = CommRingCat.ofHom (algebraMap (V.presheaf.stalk p) F) := by
    apply Spec.map_injective
    apply (cancel_mono (V.fromSpecStalk p)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      fromSpecStalk_comp_generic]
    exact L.fac_left
  have hf (a : V.presheaf.stalk p) : (f a : F) = algebraMap (V.presheaf.stalk p) F a :=
    ConcreteCategory.congr_hom hfi a
  have fmem (a : V.presheaf.stalk p) : algebraMap (V.presheaf.stalk p) F a ∈ A :=
    hf a ▸ (f a).property
  have hp : IsClosed ({p} : Set V) := by
    apply curve_isClosed_of_ne_generic hdim
    intro h
    obtain ⟨z, hz⟩ := P.exists_ord_one
    have fmem' := fmem
    rw [h] at fmem'
    have hzmem := fmem' z⁻¹
    have halg : @algebraMap (V.presheaf.stalk (genericPoint V)) F _ _
        (stalkFunctionFieldAlgebra V (genericPoint V)) z⁻¹ = z⁻¹ := by
      simp [RingHom.algebraMap_toAlgebra]
    have hn : P.Reg z⁻¹ := P.mem_valSub.mp (halg ▸ hzmem)
    change 0 ≤ P.ord z⁻¹ at hn
    rw [P.ord_inv, hz] at hn
    omega
  let := hDVR p hp
  have hr (x : F) : P.Reg x ↔ x ∈ Set.range (algebraMap (V.presheaf.stalk p) F) := by
    rw [← P.mem_valSub]
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ fmem a⟩
    obtain hx' | ⟨a, ha⟩ := ValuationRing.isInteger_or_isInteger (V.presheaf.stalk p) x
    · exact hx'
    by_cases h0 : x = 0
    · exact ⟨0, by simp [h0]⟩
    let u : A := ⟨x, hx⟩
    have hu : f a * u = 1 := by
      apply Subtype.ext
      change (f a : F) * x = 1
      rw [hf, ha, inv_mul_cancel₀ h0]
    have hau : IsUnit a := (isUnit_map_iff f.hom a).mp ⟨⟨f a, u, hu, by rwa [mul_comm]⟩, rfl⟩
    exact ⟨↑hau.unit⁻¹, by rw [map_units_inv, hau.unit_spec, ha, inv_inv]⟩
  refine ⟨⟨p, hp⟩, hr, ?_⟩
  intro q hq
  let g : V.presheaf.stalk q.1 ⟶ CommRingCat.of A := CommRingCat.ofHom <|
    (algebraMap (V.presheaf.stalk q.1) F).codRestrict A.toSubring fun a ↦
      (P.mem_valSub).mpr ((hq _).mpr ⟨a, rfl⟩)
  have hg : g ≫ i = CommRingCat.ofHom (algebraMap (V.presheaf.stalk q.1) F) := rfl
  have hsurj : Function.Surjective g := by
    intro a
    obtain ⟨b, hb⟩ := (hq _).mp (P.mem_valSub.mp a.property)
    exact ⟨b, Subtype.ext hb⟩
  let : IsLocalHom g.hom := IsLocalHom.of_surjective g.hom hsurj
  have : Mono i := ConcreteCategory.mono_of_injective i (IsFractionRing.injective A F)
  let M : S.commSq.LiftStruct := {
    l := Spec.map g ≫ V.fromSpecStalk q.1
    fac_left := by
      change Spec.map i ≫ Spec.map g ≫ V.fromSpecStalk q.1 = _
      rw [← Spec.map_comp_assoc, hg, fromSpecStalk_comp_generic]
    fac_right := by
      change (Spec.map g ≫ V.fromSpecStalk q.1) ≫ π = Spec.map k
      rw [Category.assoc, fromSpecStalk_comp_base, ← Spec.map_comp]
      apply congrArg Spec.map
      apply (cancel_mono i).mp
      rw [Category.assoc, hg, hk]
      exact curveStalkBaseHom_comp π q.1 }
  let c : Spec (.of A) := closedPoint A
  have he := congrArg (fun l : S.commSq.LiftStruct ↦ l.l c) (Subsingleton.elim M L)
  apply Subtype.ext
  change q.1 = p
  have hc : Spec.map g c = closedPoint (V.presheaf.stalk q.1) := Spec_closedPoint
  calc
    q.1 = V.fromSpecStalk q.1 (closedPoint (V.presheaf.stalk q.1)) :=
      Scheme.fromSpecStalk_closedPoint.symm
    _ = V.fromSpecStalk q.1 (Spec.map g c) := congrArg (fun t ↦ V.fromSpecStalk q.1 t) hc.symm
    _ = (Spec.map g ≫ V.fromSpecStalk q.1) c := (Scheme.Hom.comp_apply _ _ _).symm
    _ = p := he

/-- The place attached to a closed point is the normalized DVR order of its stalk. -/
lemma closed_points_equiv_places (π : V ⟶ Spec (.of K)) [IsProper π]
    (hdim : topologicalKrullDim V = 1)
    (hDVR : ∀ p : V, IsClosed ({p} : Set V) → IsDiscreteValuationRing (V.presheaf.stalk p)) :
    letI : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
    ∃ e : {p : V // IsClosed ({p} : Set V)} ≃ Place K V.functionField,
      ∀ p (x : V.functionField),
        (e p).Reg x ↔ x ∈ Set.range (algebraMap (V.presheaf.stalk p.1) V.functionField) := by
  classical
  let : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  let : Algebra K V.functionField :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ V.germToFunctionField ⊤).hom.toAlgebra
  let X := {p : V // IsClosed ({p} : Set V)}
  let dvr (p : X) := hDVR p.1 p.2
  let alg (p : X) : Algebra K (V.presheaf.stalk p.1) := (curveStalkBaseHom π p.1).hom.toAlgebra
  have tower (p : X) : IsScalarTower K (V.presheaf.stalk p.1) V.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    exact (congrArg CommRingCat.Hom.hom (curveStalkBaseHom_comp π p.1)).symm
  have hex (p : X) : ∃ P : Place K V.functionField, ∀ x : V.functionField,
      P.Reg x ↔ x ∈ Set.range (algebraMap (V.presheaf.stalk p.1) V.functionField) :=
    exists_place_of_dvr (V.presheaf.stalk p.1)
  choose e h using hex
  refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, h⟩
  · intro p q he
    obtain ⟨r, _, hr⟩ := place_has_unique_center π hdim hDVR (e p)
    exact (hr p (h p)).trans (hr q (he ▸ h q)).symm
  · intro P
    obtain ⟨p, hp, _⟩ := place_has_unique_center π hdim hDVR P
    exact ⟨p, Place.ext_of_reg_imp fun x hx ↦ (hp x).mpr ((h p x).mp hx)⟩

end AbcDConjecture.Plane
