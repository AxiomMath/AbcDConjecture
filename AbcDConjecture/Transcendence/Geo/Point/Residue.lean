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
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Residue points

`Scheme.ptRes X x` is the canonical point with values in `X.residueField x`.
A field-valued point `a` factors through the canonical point at its support via `a.evalRes`.
The range of this map is the smallest subfield over which `a` is defined.

For affine schemes, `Sp.osEquiv` and `Sp.resEquiv` identify the stalk and residue field
with the corresponding constructions on the coordinate ring. The primed maps, such as
`a.evalRes'`, let callers specify the support explicitly when working with dependent types.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry

open AbcDConjecture.AlgebraicGeometry.Scheme (Raw RegAt exists_regAt rawOf rawOf_apply)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (stalkMapAt)

universe u
variable {X Y Z : Scheme.{u}}
variable {K L : Type u} [Field K] [Field L]
variable {R A : Type u} [CommRing R] [CommRing A]

namespace Scheme

open _root_.AlgebraicGeometry.Scheme (fromSpecResidueField_apply residueFieldMap_id
  residueFieldMap_comp)

/-- Residue ring hom from the stalk. -/
def res (X : Scheme.{u}) (x : X) : X.presheaf.stalk x →+* X.residueField x :=
  (X.residue x).hom

lemma res_surjective (x : X) : Function.Surjective (Scheme.res X x) :=
  X.residue_surjective _

instance (x : X) : IsLocalHom (Scheme.res X x) :=
  .of_surjective _ (res_surjective x)

/-- The canonical residue point. -/
def ptRes (X : Scheme.{u}) (x : X) : Scheme.pt X (X.residueField x) :=
  ⟨X.fromSpecResidueField x⟩

lemma ptRes_def (x : X) : Scheme.ptRes X x = (Scheme.ptOs X x).map (Scheme.res X x) := rfl

instance (x : X) : IsPreimmersion (Scheme.ptRes X x).hom :=
  inferInstanceAs (IsPreimmersion (X.fromSpecResidueField x))

lemma ptRes_map_injective (x : X) :
    Function.Injective ((Scheme.ptRes X x).map : (X.residueField x →+* A) → _) := by
  intro f g h
  rw [ptRes_def, pt.map_map, pt.map_map] at h
  ext r
  obtain ⟨a, rfl⟩ := res_surjective x r
  exact RingHom.congr_fun (ptOs_map_injective x h) a

namespace pt

@[simp] lemma support_ptRes (x : X) : (Scheme.ptRes X x).support = x :=
  fromSpecResidueField_apply ..

@[simp] lemma evalOs'_ptRes (x : X) :
    (Scheme.ptRes X x).evalOs' x (support_ptRes x) = Scheme.res X x :=
  ptOs_map_injective x (ptOs_map_evalOs' ..)

@[simp] lemma eval_ptRes (x : X) (s : Raw X) :
    (Scheme.ptRes X x).eval s = Scheme.res X x (s x) := by
  rw [eval_def' _ x (support_ptRes _), evalOs'_ptRes]

/-- Evaluation on the residue field at a specified point. -/
def evalRes' (a : Scheme.pt X K) (x : X) (h : a.support = x) : X.residueField x →+* K :=
  IsLocalRing.ResidueField.lift (R := X.presheaf.stalk x) (a.evalOs' x h)

/-- Evaluation on the residue field. -/
def evalRes (a : Scheme.pt X K) : X.residueField a.support →+* K :=
  a.evalRes' _ rfl

lemma evalRes'_comp_res (a : Scheme.pt X K) (x : X) (h : a.support = x) :
    (a.evalRes' x h).comp (Scheme.res X x) = a.evalOs' x h := rfl

@[simp] lemma ptRes_map_evalRes' (a : Scheme.pt X K) (x : X) (h : a.support = x) :
    (Scheme.ptRes X x).map (a.evalRes' x h) = a := by
  rw [ptRes_def, map_map, evalRes'_comp_res, ptOs_map_evalOs']

@[simp] lemma ptRes_map_evalRes (a : Scheme.pt X K) :
    (Scheme.ptRes X a.support).map a.evalRes = a :=
  ptRes_map_evalRes' a _ rfl

@[simp] lemma evalRes'_ptRes (x : X) :
    (Scheme.ptRes X x).evalRes' x (support_ptRes x) = RingHom.id _ :=
  ptRes_map_injective x ((ptRes_map_evalRes' ..).trans (map_id _).symm)

@[simp] lemma evalRes'_ptRes_map (x : X) (f : X.residueField x →+* K)
    (h : ((Scheme.ptRes X x).map f).support = x) :
    ((Scheme.ptRes X x).map f).evalRes' x h = f :=
  ptRes_map_injective x (ptRes_map_evalRes' ..)

lemma eval_eq_evalRes (a : Scheme.pt X K) (s : Raw X) :
    a.eval s = a.evalRes (Scheme.res X a.support (s a.support)) := rfl

lemma range_eval (a : Scheme.pt X K) : Set.range a.eval = Set.range a.evalRes := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, (eval_eq_evalRes ..).symm⟩
  rintro _ ⟨r, rfl⟩
  obtain ⟨z, rfl⟩ := res_surjective _ r
  obtain ⟨s, _, rfl⟩ := exists_regAt X z
  exact ⟨s, eval_eq_evalRes ..⟩

lemma range_evalRes' (a : Scheme.pt X K) (x : X) (h : a.support = x) :
    Set.range (a.evalRes' x h) = Set.range a.eval := by
  subst x
  exact (range_eval a).symm

end pt

namespace Hom

variable (f : X ⟶ Y)

/-- Induced residue field map. -/
def mapRes (x : X) : Y.residueField (f x) →+* X.residueField x :=
  (f.residueFieldMap x).hom

lemma mapRes_res (x : X) (r : Y.presheaf.stalk (f x)) :
    Scheme.Hom.mapRes f x (Scheme.res Y (f x) r) = Scheme.res X x ((f.stalkMap x).hom r) := rfl

lemma pt_ptRes (x : X) :
    Scheme.Hom.pt f (Scheme.ptRes X x) = (Scheme.ptRes Y (f x)).map (Scheme.Hom.mapRes f x) :=
  Scheme.pt.ext (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm

lemma bijective_mapRes_of_surjective {x : X} (hf : Function.Surjective (f.stalkMap x).hom) :
    Function.Bijective (Scheme.Hom.mapRes f x) := by
  refine ⟨(Scheme.Hom.mapRes f x).injective, fun k ↦ ?_⟩
  obtain ⟨a, rfl⟩ := res_surjective x k
  obtain ⟨r, rfl⟩ := hf a
  exact ⟨_, Scheme.Hom.mapRes_res f x r⟩

lemma bijective_mapRes [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (Scheme.Hom.mapRes f x) :=
  Scheme.Hom.bijective_mapRes_of_surjective f (SurjectiveOnStalks.stalkMap_surjective f x)

end Hom

namespace pt

variable {S : Scheme.{u}} {i : X ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ S} {g : Z ⟶ S}

/-- The residue subfield. -/
def evalField (a : Scheme.pt X K) : Subfield K := a.evalRes.fieldRange

lemma coe_evalField (a : Scheme.pt X K) : (a.evalField : Set K) = Set.range a.eval :=
  (range_eval _).symm

@[simp] lemma evalField_ptRes (x : X) : (Scheme.ptRes X x).evalField = ⊤ := by
  rw [← SetLike.coe_set_eq, coe_evalField, ← range_evalRes' _ x (support_ptRes _),
    evalRes'_ptRes]
  exact Set.range_id

end pt
end Scheme

open Scheme.pt

namespace Sp

local instance (x : Sp R) : (x.asIdeal : Ideal R).IsPrime := x.isPrime

/-- Standard identification of the stalk. -/
def osEquiv (x : Sp R) : (Sp R).presheaf.stalk x ≃+* Localization.AtPrime x.asIdeal :=
  (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv

/-- Standard identification of the residue field. -/
def resEquiv (x : Sp R) : (Sp R).residueField x ≃+* x.asIdeal.ResidueField :=
  (_root_.AlgebraicGeometry.Scheme.Spec.residueFieldIso (.of R) x).commRingCatIsoToRingEquiv

lemma osEquiv_raw (x : Sp R) (r : R) :
    osEquiv x (raw r x) = algebraMap R _ r := by
  apply (osEquiv x).symm.injective
  rw [RingEquiv.symm_apply_apply, raw_eq_germ]
  exact (ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv x) r).symm

lemma osEquiv_ptOs (x : Sp R) (r : R) :
    osEquiv x ((Scheme.ptOs (Sp R) x).toRingHom r) = algebraMap R _ r := by
  rw [← raw_apply, osEquiv_raw]

lemma resEquiv_res (x : Sp R) (r : (Sp R).presheaf.stalk x) :
    resEquiv x (Scheme.res (Sp R) x r) = IsLocalRing.residue _ (osEquiv x r) := rfl

lemma resEquiv_ptRes (x : Sp R) (r : R) :
    resEquiv x ((Scheme.ptRes (Sp R) x).toRingHom r) = algebraMap R _ r := by
  rw [Scheme.ptRes_def, toRingHom_map, RingHom.comp_apply, resEquiv_res, osEquiv_ptOs]
  rfl

lemma isLocalization_ptOs (x : Sp R) :
    letI := (Scheme.ptOs (Sp R) x).toRingHom.toAlgebra
    IsLocalization.AtPrime ((Sp R).presheaf.stalk x) (x.asIdeal : Ideal R) := by
  let := (Scheme.ptOs (Sp R) x).toRingHom.toAlgebra
  let e : (Sp R).presheaf.stalk x ≃ₐ[R] Localization.AtPrime x.asIdeal :=
    { osEquiv x with commutes' := osEquiv_ptOs x }
  exact (IsLocalization.isLocalization_iff_of_algEquiv _ e).mpr inferInstance

end Sp

namespace Scheme.pt

lemma range_evalOs' (a : Scheme.pt X K) (x : X) (h : a.support = x) :
    Set.range (a.evalOs' x h) = Set.range a.eval := by
  rw [← evalRes'_comp_res, RingHom.coe_comp, Set.range_comp, (res_surjective _).range_eq,
    Set.image_univ, range_evalRes']

lemma range_evalOs (a : Scheme.pt X K) : Set.range a.evalOs = Set.range a.eval :=
  range_evalOs' a _ rfl

lemma mem_evalField_frac (a : Scheme.pt X K) (p : R →+* X.presheaf.stalk a.support)
    (M : Submonoid R) (hp : letI := p.toAlgebra; IsLocalization M (X.presheaf.stalk a.support))
    (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.evalOs (p s) ≠ 0 ∧ k = a.evalOs (p r) / a.evalOs (p s) := by
  have he : (a.evalField : Set K) = Set.range a.evalOs := by
    rw [coe_evalField, range_evalOs]
  constructor
  · let := p.toAlgebra
    have : IsLocalization M (X.presheaf.stalk a.support) := hp
    intro hk
    obtain ⟨z, rfl⟩ := he.le hk
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj M z
    have hu : a.evalOs (p s) ≠ 0 := ((IsLocalization.map_units _ s).map a.evalOs).ne_zero
    exact ⟨r, s, hu, (eq_div_iff hu).mpr (by rw [← map_mul]; exact congrArg a.evalOs h)⟩
  · rintro ⟨r, s, -, rfl⟩
    exact a.evalField.div_mem (he.ge ⟨_, rfl⟩) (he.ge ⟨_, rfl⟩)

lemma mem_evalField_sp (a : Scheme.pt (Sp R) K) (k : K) :
    k ∈ a.evalField ↔
      ∃ r s, a.toRingHom s ≠ 0 ∧ k = a.toRingHom r / a.toRingHom s := by
  simp only [← Sp.eval_raw]
  simp only [eval_def, Sp.raw_apply]
  exact mem_evalField_frac a _ _ (Sp.isLocalization_ptOs _) k

lemma evalField_eq_sp (a : Scheme.pt (Sp R) K) :
    a.evalField = Subfield.closure (Set.range a.toRingHom) := by
  refine le_antisymm ?_ (Subfield.closure_le.mpr (by
    rw [coe_evalField]
    rintro _ ⟨r, rfl⟩
    exact ⟨_, Sp.eval_raw ..⟩))
  intro k hk
  obtain ⟨r, s, _, rfl⟩ := (mem_evalField_sp a k).mp hk
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨r, rfl⟩)
    (Subfield.subset_closure ⟨s, rfl⟩)

lemma surjective_toRingHom_ptRes (x : Sp K) :
    Function.Surjective (Scheme.ptRes (Sp K) x).toRingHom := by
  let a := Scheme.ptRes (Sp K) x
  have ht : a.toRingHom.fieldRange = ⊤ := by
    rw [← evalField_ptRes x]
    change _ = a.evalField
    rw [evalField_eq_sp]
    exact (Subfield.closure_eq a.toRingHom.fieldRange).symm
  exact Set.range_eq_univ.mp (SetLike.coe_set_eq.mpr ht)

lemma mapRes_comp_pt_ptRes (i : X ⟶ Y) (f : Y ⟶ Sp R) (x : X) :
    (Scheme.Hom.mapRes i x).comp (Scheme.Hom.pt f (Scheme.ptRes Y (i x))).toRingHom =
      (Scheme.Hom.pt (i ≫ f) (Scheme.ptRes X x)).toRingHom := by
  rw [← Sp.toRingHom_map, ← pt_map, ← Scheme.Hom.pt_ptRes i, pt_comp]

end Scheme.pt

end AbcDConjecture.AlgebraicGeometry
