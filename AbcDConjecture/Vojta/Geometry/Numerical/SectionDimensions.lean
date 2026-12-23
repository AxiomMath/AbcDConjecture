/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Pi
public import AbcDConjecture.Transcendence.Geo.ModSh.Push
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import AbcDConjecture.Transcendence.Geo.ModSh.Map
import AbcDConjecture.Transcendence.Geo.Proj.Twist
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Transcendence.Geo.QC.Comparison
import AbcDConjecture.Transcendence.Geo.QC.LineDuality
import AbcDConjecture.Transcendence.Geo.QC.Projective
import AbcDConjecture.Transcendence.Geo.QC.Scalar
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.RingHom
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of projective sections

Global sections of finitely presented modules on projective schemes over a field are finite.
Their dimensions are additive under products and satisfy low-degree short exact sequence
inequalities, with equality when the first term is acyclic. On an integral projective scheme,
effectivity of a line bundle is equivalent to positivity of its section dimension.
-/

public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry CategoryTheory Function
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (𝒪 Line Raw atGen)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (map𝒪 spSections comp_spSections)
open AbcDConjecture.Transcendence ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}}

section

variable (π : X ⟶ Sp k) {F G H : ModSh.{0, 0, 0} (𝒪 X)}

/-- Global sections with the `k`-module structure induced by `π`. -/
@[expose] def S (_π : X ⟶ Sp k) (F : ModSh.{0, 0, 0} (𝒪 X)) :=
  F.Sections

instance : AddCommGroup (S π F) :=
  inferInstanceAs (AddCommGroup F.Sections)

instance : Module k (S π F) :=
  Module.compHom F.Sections (spSections π)

/-- A finitely presented module on a projective scheme has finitely many independent sections. -/
theorem finite_S [IsProjective π] (hf : F.FP) : Module.Finite k (S π F) :=
  QC.FiniteFor.sections (QC.finite_projective π) hf

private def map (u : F.Hom G) : S π F →ₗ[k] S π G where
  toFun := u.sections
  map_add' := map_add _
  map_smul' c s := u.sections.map_smul (spSections π c) s

/-- The dimension of the space of global sections. -/
@[expose] def h0 (π : X ⟶ Sp k) (F : ModSh.{0, 0, 0} (𝒪 X)) : ℤ :=
  Module.finrank k (S π F)

theorem h0_congr (u : F.Hom G) (hu : ∀ x, Bijective (u x)) :
    h0 π F = h0 π G := by
  have h : Bijective u.sections := by
    apply (G.hZero.bijective.of_comp_iff' u.sections).mp
    rw [show G.hZero ∘ u.sections = u.H 0 ∘ F.hZero from (funext u.H_hZero).symm]
    exact (u.bijective_H hu 0).comp F.hZero.bijective
  exact congrArg Int.ofNat (LinearEquiv.ofBijective (map π u) h).finrank_eq

theorem h0_push (j : Y ⟶ X) (M : ModSh.{0, 0, 0} (𝒪 Y)) :
    h0 π ((map𝒪 j).pushMod M) = h0 (j ≫ π) M := by
  let c := ((map𝒪 j).counitMod M).sections
  let f : S π ((map𝒪 j).pushMod M) →ₗ[k] S (j ≫ π) M :=
    { toFun := c
      map_add' := map_add _
      map_smul' := by
        intro x s
        change ((map𝒪 j).pushMod M).Sections at s
        change c (spSections π x • s) = spSections (j ≫ π) x • c s
        rw [comp_spSections]
        exact c.map_smulₛₗ .. }
  exact congrArg Int.ofNat (LinearEquiv.ofBijective f
    ((map𝒪 j).isPush_counitMod M).bijective_sections).finrank_eq

variable [IsProjective π]

theorem h0_prod (hf : F.FP) (hg : G.FP) :
    h0 π (F.prod G) = h0 π F + h0 π G := by
  have := finite_S π hf
  have := finite_S π hg
  let e : S π (F.prod G) ≃ₗ[k] S π F × S π G :=
    { F.prodSections G with
      map_smul' := fun c s ↦ (F.prodSections G).map_smul (spSections π c) s }
  rw [h0, h0, h0, e.finrank_eq, Module.finrank_prod, Nat.cast_add]

/-- In degree zero, the dimension difference is the dimension of the image of the section map.
It reaches the dimension of the last term when the first term is acyclic. -/
theorem h0_shortExact {u : F.Hom G} {p : G.Hom H} (h : ShortExact u p)
    (hg : G.FP) (hh : H.FP) :
    0 ≤ h0 π G - h0 π F ∧ h0 π G - h0 π F ≤ h0 π H ∧
      (F.Acyclic → h0 π G - h0 π F = h0 π H) := by
  have := finite_S π hg
  have := finite_S π hh
  have e : Exact u.sections p.sections := by
    intro x
    rw [← H.hZero.injective.eq_iff, map_zero, ← Hom.H_hZero, h.les.mid 0]
    unfold Set.range
    change (∃ a, _) ↔ _
    rw [F.hZero.surjective.exists]
    simp_rw [Hom.H_hZero, G.hZero.injective.eq_iff]
    rfl
  have e' : Exact (map π u) (map π p) := e
  have hi : Injective (map π u) := by
    change Injective u.sections
    intro s t hst
    ext x
    exact h.inj x (congrArg (fun a => a.app x ()) hst)
  have hr : h0 π G - h0 π F = (Module.finrank k (map π p).range : ℤ) := by
    rw [h0, h0, ← (map π p).finrank_range_add_finrank_ker,
      e'.linearMap_ker_eq, LinearMap.finrank_range_of_inj hi, Nat.cast_add, add_sub_cancel_right]
  rw [hr, h0]
  refine ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Submodule.finrank_le _), fun ha => ?_⟩
  rw [LinearMap.range_eq_top.mpr (show Surjective (map π p) from h.surjective_sections ha),
    finrank_top]

end

variable (π : X ⟶ Sp k) {L B : Line X}

/-- The dimension of the space of global sections of a line bundle. -/
@[expose] def hd (π : X ⟶ Sp k) (L : Line X) : ℤ :=
  h0 π L.toMod

section

variable [IsIntegral X] {s : Raw X}

/-- On an integral scheme a regular section vanishes in a stalk only if it is zero. -/
theorem reg_ne_zero_iff (hs : L.Reg s) (x : X) :
    s ≠ 0 ↔ s x ≠ 0 := by
  refine ⟨fun h hx ↦ h (hs.eq_of_atGen_eq L.reg_zero ?_), fun h e ↦ h (congrFun e x)⟩
  rw [map_zero]
  have e := (hs x).toFn
  rw [hx, map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (L.coeff_ne_zero x)

theorem gen_unit_of_ne (hs : L.Reg s) (h : s ≠ 0) :
    IsUnit (s (genericPoint X)) := by
  change IsUnit (atGen X s)
  exact isUnit_iff_ne_zero.mpr ((reg_ne_zero_iff hs (genericPoint X)).mp h)

/-- A line bundle on an integral projective scheme is effective exactly when it has a
nonzero global section. -/
theorem eff_iff_hd [IsProjective π] : Eff L ↔ 0 < hd π L := by
  have := finite_S π L.fp
  rw [hd, h0, Int.natCast_pos, Module.finrank_pos_iff]
  change Eff L ↔ Nontrivial L.toMod.Sections
  constructor
  · rintro ⟨s, hs, x, hx⟩
    exact ⟨L.sectionOfReg _ hs, 0, fun e ↦ hx.ne_zero (congrArg (fun a => a.app x ()) e)⟩
  · intro h
    obtain ⟨s, hne⟩ := exists_ne (0 : L.toMod.Sections)
    have hs := L.reg_sections s
    exact ⟨_, hs, _, gen_unit_of_ne hs (fun e ↦ hne (by ext x; exact congrFun e x))⟩

end

end AbcDConjecture.Vojta.Geometry.Numerical
