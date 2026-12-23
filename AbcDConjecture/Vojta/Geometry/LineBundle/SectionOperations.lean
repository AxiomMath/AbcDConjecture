/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.LineBundle.RationalSections
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Inseparable
public import Mathlib.Topology.Neighborhoods
public import Mathlib.Topology.Sober
import AbcDConjecture.Transcendence.Geo.ModSh.Top
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Order.Filter.Basic

/-!
# Operations on rational sections

Stalk coordinates are related to generic coordinates by the change-of-frame coefficient.
Regularity of a rational section on a set is equivalent to having a raw representative regular
on that set, in particular a global section for a rational section regular everywhere.
-/

public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Filter Topology AbcDConjecture
open AbcDConjecture.Vojta.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

namespace AbcDConjecture.AlgebraicGeometry.Scheme

lemma atGen_unit_ne_zero (X : Scheme.{0}) [IsIntegral X] (u : X.Rawˣ) :
    X.atGen u.val ≠ 0 :=
  (u.isUnit.map (X.atGen)).ne_zero

lemma toFn_inv_mem (X : Scheme.{0}) [IsIntegral X] {x : X} {a : X.presheaf.stalk x}
    (ha : IsUnit a) : (algebraMap (X.presheaf.stalk x) X.functionField a)⁻¹ ∈ X.fnLocal x := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  exact ⟨b, (inv_eq_of_mul_eq_one_right <| by rw [← map_mul, hb, map_one]).symm⟩

lemma Hom.spFn_mem {R : Type} [CommRing R] (π : X ⟶ Spec (.of R)) (x : X) (a : R) :
    spFn π a ∈ X.fnLocal x :=
  ⟨spOs π x a, toFn_spOs π x a⟩

lemma Hom.mapFn_mem (p : X ⟶ Y) [IsDominant p] {x : X} {f : Y.functionField}
    (hf : f ∈ Y.fnLocal (p x)) : mapFn p f ∈ X.fnLocal x := by
  obtain ⟨a, rfl⟩ := hf
  rw [mapFn_toFn]
  exact X.toFn_mem ..

end AbcDConjecture.AlgebraicGeometry.Scheme

namespace AbcDConjecture.Transcendence.LineBundle

variable {L M : X.Line} {x : X} {s t : X.Raw} {f g : X.functionField}

/-- A regular section's stalk value is its generic value multiplied by the frame coefficient. -/
lemma RegAt.toFn (hs : L.RegAt x s) :
    algebraMap (X.presheaf.stalk x) X.functionField (s x) = L.coeff x * X.atGen s := by
  let u := (L.exists_frame' x).choose
  have hu : L.RegAt x u.val := (L.exists_frame' x).choose_spec
  let t : X.Raw := ↑(u⁻¹) * s
  have ht : X.RegAt x t := hu.frame_iff'.mp hs
  rw [← (show u.val * t = s from u.mul_inv_cancel_left s)]
  rw [Pi.mul_apply, map_mul, map_mul, ht.toFn, ← mul_assoc]
  exact congrArg (· * X.atGen t) (div_mul_cancel₀ _ (X.atGen_unit_ne_zero u)).symm

lemma RegAt.atGen_ne_zero (hs : L.RegAt x s) (hs' : IsUnit (s x)) :
    X.atGen s ≠ 0 := by
  intro he
  exact (hs'.map (algebraMap (X.presheaf.stalk x) X.functionField)).ne_zero
    (by rw [hs.toFn, he, mul_zero])

lemma RegAt.coeff_eq {u : X.Rawˣ} (hu : L.RegAt x u.val) :
    L.coeff x = algebraMap (X.presheaf.stalk x) X.functionField (u.val x) / X.atGen u :=
  (eq_div_iff (X.atGen_unit_ne_zero u)).mpr hu.toFn.symm

lemma coeff_ne_zero (L : X.Line) (x : X) : L.coeff x ≠ 0 := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  rw [hu.coeff_eq]
  exact div_ne_zero ((Pi.isUnit_iff.mp u.isUnit x).map _).ne_zero (X.atGen_unit_ne_zero u)

lemma coeff_genericPoint (L : X.Line) :
    L.coeff (genericPoint X) = 1 := by
  obtain ⟨u, hu⟩ := L.exists_frame' (genericPoint X)
  rw [hu.coeff_eq, X.toFn_genericPoint]
  exact div_self (X.atGen_unit_ne_zero u)

lemma coeff_one (x : X) : (1 : X.Line).coeff x = 1 := by
  have h : (1 : X.Line).RegAt x (1 : X.Rawˣ).val := regAt_one ..
  rw [h.coeff_eq, Units.val_one, Pi.one_apply, map_one, map_one, div_one]

lemma coeff_mul (L M : X.Line) (x : X) :
    (L * M).coeff x = L.coeff x * M.coeff x := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  have h : (L * M).RegAt x (u * v).val := hu.mul hv
  rw [h.coeff_eq, hu.coeff_eq, hv.coeff_eq, Units.val_mul, Pi.mul_apply, map_mul, map_mul,
    mul_div_mul_comm]

/-- The frame coefficient as a multiplicative function of the line bundle. -/
@[expose] def coeffHom (x : X) : X.Line →* X.functionField :=
  ⟨⟨fun L ↦ L.coeff x, coeff_one x⟩, fun L M ↦ coeff_mul L M x⟩

lemma coeff_pow (L : X.Line) (n : ℕ) (x : X) :
    (L ^ n).coeff x = L.coeff x ^ n := map_pow (coeffHom x) L n

lemma coeff_inv (L : X.Line) (x : X) :
    L⁻¹.coeff x = (L.coeff x)⁻¹ := map_inv (coeffHom x) L

lemma coeff_div (L M : X.Line) (x : X) :
    (L / M).coeff x = L.coeff x / M.coeff x := map_div (coeffHom x) L M

lemma coeff_lineMap (p : X ⟶ Y) [IsDominant p] (L : Y.Line) (x : X) :
    (p.lineMap L).coeff x = mapFn p (L.coeff (p x)) := by
  obtain ⟨u, hu⟩ := L.exists_frame' (p x)
  have h : (p.lineMap L).RegAt x (Units.map p.rawMap.toMonoidHom u).val := hu.pull p x
  rw [h.coeff_eq, hu.coeff_eq]
  change algebraMap (X.presheaf.stalk x) X.functionField (p.rawMap u x) /
    X.atGen (p.rawMap u) = _
  rw [map_div₀ (mapFn p).hom, p.atGen_rawMap, mapFn_toFn, p.rawMap_apply]

lemma regular_one : (1 : X.Line).Regular x f ↔ f ∈ X.fnLocal x := by
  rw [Regular, coeff_one, one_mul]

lemma Regular.mul (hf : L.Regular x f) (hg : M.Regular x g) :
    (L * M).Regular x (f * g) := by
  rw [Regular, coeff_mul, mul_mul_mul_comm]
  exact mul_mem hf hg

lemma Regular.pow (hf : L.Regular x f) (n : ℕ) :
    (L ^ n).Regular x (f ^ n) := by
  rw [Regular, coeff_pow, ← mul_pow]
  exact pow_mem hf _

lemma Regular.pull (p : X ⟶ Y) [IsDominant p] {L : Y.Line} {f : Y.functionField}
    (hf : L.Regular (p x) f) : (p.lineMap L).Regular x (mapFn p f) := by
  rw [Regular, coeff_lineMap, ← map_mul (mapFn p).hom]
  exact p.mapFn_mem hf

lemma RegAt.regular (hs : L.RegAt x s) : L.Regular x (X.atGen s) :=
  ⟨s x, hs.toFn⟩

lemma RegAt.regular_inv (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    L⁻¹.Regular x (X.atGen s)⁻¹ := by
  rw [Regular, coeff_inv, ← mul_inv, ← hs.toFn]
  exact X.toFn_inv_mem hu

/-- A rational section is regular at `x` if it has a raw representative regular at `x`. -/
lemma regular_iff :
    L.Regular x f ↔ ∃ s, L.RegAt x s ∧ X.atGen s = f := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s, L.RegAt x s ∧ s x = a := L.toMod.exists_regAt a
    exact ⟨s, hs, mul_left_cancel₀ (L.coeff_ne_zero x) (hs.toFn.symm.trans ha)⟩
  · rintro ⟨s, hs, rfl⟩
    exact hs.regular

lemma Regular.eventually (hf : L.Regular x f) :
    ∀ᶠ y in 𝓝 x, L.Regular y f := by
  obtain ⟨s, hs, rfl⟩ := regular_iff.mp hf
  exact hs.eventually.mono fun _ h ↦ h.regular

lemma regular_genericPoint (L : X.Line) (f : X.functionField) : L.Regular (genericPoint X) f := by
  rw [Regular, coeff_genericPoint, one_mul]
  exact ⟨f, X.toFn_genericPoint f⟩

lemma regAt_iff_toFn :
    L.RegAt x s ↔ ∀ᶠ y in 𝓝 x,
      algebraMap (X.presheaf.stalk y) X.functionField (s y) = L.coeff y * X.atGen s := by
  refine ⟨fun hs ↦ hs.eventually.mono fun _ h ↦ h.toFn, fun hs ↦ ?_⟩
  obtain ⟨t, ht, hg⟩ := regular_iff.mp (show L.Regular x (X.atGen s) from
    ⟨s x, hs.self_of_nhds⟩)
  apply ht.congr
  filter_upwards [hs, ht.eventually] with y hs hy
  apply X.toFn_injective y
  rw [hs, hy.toFn, hg]

lemma RegAt.eq_apply (hs : L.RegAt x s) (ht : L.RegAt x t)
    (h : X.atGen s = X.atGen t) : s x = t x := by
  apply X.toFn_injective x
  rw [hs.toFn, ht.toFn, h]

lemma Reg.eq_of_atGen_eq (hs : L.Reg s) (ht : L.Reg t) (h : X.atGen s = X.atGen t) :
    s = t :=
  funext fun x ↦ (hs x).eq_apply (ht x) h

/-- Extend a rational section to the full domain of regularity, with zero elsewhere. -/
def extendFn (L : X.Line) (f : X.functionField) : X.Raw :=
  open Classical in
  fun x ↦ if h : ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = L.coeff x * f
    then h.choose else 0

lemma Regular.toFn_extendFn (hf : L.Regular x f) :
    algebraMap (X.presheaf.stalk x) X.functionField (L.extendFn f x) = L.coeff x * f := by
  change ∃ a, algebraMap (X.presheaf.stalk x) X.functionField a = L.coeff x * f at hf
  rw [extendFn, dite_eq_left hf]
  exact hf.choose_spec

lemma atGen_extendFn (L : X.Line) (f : X.functionField) : X.atGen (L.extendFn f) = f := by
  simpa only [X.atGen_apply, X.toFn_genericPoint, coeff_genericPoint, one_mul]
    using (L.regular_genericPoint f).toFn_extendFn

lemma Regular.regAt_extendFn (hf : L.Regular x f) :
    L.RegAt x (L.extendFn f) := by
  rw [regAt_iff_toFn, atGen_extendFn]
  exact hf.eventually.mono fun _ h ↦ h.toFn_extendFn

lemma regular_on_iff {U : Set X} :
    (∀ x ∈ U, L.Regular x f) ↔ ∃ s, L.RegOn U s ∧ X.atGen s = f := by
  constructor
  · exact fun h ↦ ⟨_, fun x hx ↦ (h x hx).regAt_extendFn, atGen_extendFn L f⟩
  · rintro ⟨s, hs, rfl⟩ x hx
    exact (hs hx).regular

/-- Rational sections regular at every point are precisely the generic values of global sections. -/
lemma regular_everywhere_iff :
    (∀ x, L.Regular x f) ↔ ∃ s, L.Reg s ∧ X.atGen s = f := by
  constructor
  · exact fun h ↦ ⟨_, fun x ↦ (h x).regAt_extendFn, atGen_extendFn L f⟩
  · rintro ⟨s, hs, rfl⟩ x
    exact (hs x).regular

end AbcDConjecture.Transcendence.LineBundle

open AbcDConjecture.Transcendence.LineBundle

namespace AbcDConjecture.Vojta.Geometry

lemma eff_iff_regular {L : X.Line} :
    Eff L ↔ ∃ f : X.functionField, f ≠ 0 ∧ ∀ x, L.Regular x f := by
  constructor
  · rintro ⟨s, hs, x, hx⟩
    exact ⟨_, (hs x).atGen_ne_zero hx, fun y ↦ (hs y).regular⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨s, hs, rfl⟩ := regular_everywhere_iff.mp h
    exact ⟨s, hs, genericPoint X, isUnit_iff_ne_zero.mpr hf⟩

end AbcDConjecture.Vojta.Geometry
