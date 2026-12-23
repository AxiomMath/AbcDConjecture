/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Log.Diff
public import AbcDConjecture.Transcendence.Geo.Log.Family
public import AbcDConjecture.Transcendence.Geo.Log.FormsSh
public import AbcDConjecture.Transcendence.Geo.Log.LogSch
public import AbcDConjecture.Transcendence.Geo.Log.Prelog
public import AbcDConjecture.Transcendence.Geo.Log.PrelogSh
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Log.Admissible
import AbcDConjecture.Transcendence.Geo.Log.Kaehler
import AbcDConjecture.Transcendence.Geo.Log.Ordinary
import AbcDConjecture.Transcendence.Geo.ModSh.Top
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# The Chern cocycle of a framed line

The logarithmic derivatives of local frames agree modulo regular one-forms,
giving degree-one cohomology classes by stalkwise gluing.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Vojta.Geometry.NumericalDimension

open _root_.AlgebraicGeometry _root_.CategoryTheory Filter Topology Transcendence
open AbcDConjecture.AlgebraicGeometry (IsProjective Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw 𝒪)

variable {k : Type} [Field k] {X : Scheme.{0}} (π : X ⟶ Sp k)

/-- Equip the source and target with the log structures of units. -/
abbrev fam : LogFam (.units (Sp k)) := ⟨.units X, LogSch.unitsMap π⟩

/-- Relative one-forms for the log structures of units. -/
abbrev cot : ModSh (𝒪 X) := (fam π).diff.omega

/-- The derivation presentation at a stalk of the cotangent sheaf. -/
abbrev D (x : X) : Diff (Prelog.units (X.presheaf.stalk x)) := (fam π).diff.stalk x

/-- The cotangent sheaf of a projective scheme over a field is finitely presented. -/
lemma fp [IsProjective π] : (cot π).FP := by
  have := IsProjective.isProper π
  have : LocallyOfFiniteType (fam π).π.hom := inferInstanceAs (LocallyOfFiniteType π)
  have : IsLocallyNoetherian (fam π).X := LocallyOfFiniteType.isLocallyNoetherian π
  exact LogFam.Admissible.omega_fp (A := fam π) (Or.inl (LogSch.unitsMap_strict π))

/-- Differentiate a raw function stalk by stalk. -/
def d (a : Raw X) : (cot π).Raw := fun x => (D π x).dx (a x)

lemma d_reg {x : X} {a : Raw X} (h : (𝒪 X).RegAt x a) : (cot π).RegAt x (d π a) :=
  (fam π).diff.map_dx.regAt h

/-- Logarithmic derivative of a raw unit. -/
def dl (a : (Raw X)ˣ) : (cot π).Raw := (a⁻¹ : (Raw X)ˣ).val • d π a

lemma dl_mul (a b : (Raw X)ˣ) : dl π (a * b) = dl π a + dl π b := by
  have u : d π (a * b : (Raw X)ˣ) = a.val • d π b + b.val • d π a :=
    funext fun x => (D π x).dx_mul _ _
  rw [dl, u, smul_add, ← mul_smul, ← mul_smul, mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul, mul_one, mul_comm b⁻¹.val, mul_assoc, Units.inv_mul, mul_one,
    add_comm]
  rfl

/-- A choice of local frame at each point. -/
def fr (L : Line X) (x : X) : (Raw X)ˣ := (L.exists_frame x).choose

lemma fr_reg (L : Line X) (x : X) : L.RegAt x (fr L x).val := (L.exists_frame x).choose_spec

/-- The raw one-form representing the Chern cocycle near a point. -/
def ch (L : Line X) (x : X) : (cot π).Raw := dl π (fr L x)

lemma ch_coh (L : Line X) (x : X) :
    ∀ᶠ y in 𝓝 x, (cot π).RegAt y (ch π L x - ch π L y) := by
  filter_upwards [(fr_reg L x).eventually] with y hy
  let u := (fr L y)⁻¹ * fr L x
  have h : (𝒪 X).RegAt y u.val := (fr_reg L y).frame_iff.mp hy
  rw [ch, ch, show fr L x = fr L y * u from (mul_inv_cancel_left ..).symm,
    dl_mul, add_sub_cancel_left]
  exact h.units_inv.smul (d_reg π h)

/-- The relative map of unit prelogs at a point. -/
abbrev pre (x : X) := (fam π).π.log.stalk x

lemma strict (x : X) : (pre π x).IsStrict := LogSch.unitsMap_strict π x

/-- For the unit log structures, ordinary differentials span each stalk of `cot`. -/
@[elab_as_elim]
lemma diff_ind {x : X} {P : cot π x → Prop} (w : cot π x)
    (dx : ∀ a, P ((D π x).dx a))
    (add : ∀ a b, P a → P b → P (a + b))
    (smul : ∀ (c : 𝒪 X x) a, P a → P (c • a)) :
    P w := by
  obtain ⟨u, rfl⟩ := (Diff.rel_ordinary_bijective (strict π x)).2 w
  refine Diff.triv_induction u ?_ ?_ ?_
  · intro a; rw [Diff.Allows.omegaMap_dx]; exact dx a
  · intro u v hu hv; rw [map_add]; exact add _ _ hu hv
  · intro c u hu; rw [LinearMap.map_smulₛₗ]; exact smul _ _ hu

end AbcDConjecture.Vojta.Geometry.NumericalDimension
