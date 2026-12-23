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
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.Twist
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.QC.Scalar
public import AbcDConjecture.Transcendence.Geo.TopSite.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Duality for powers of a line bundle

`HasDuality` means that the cohomology in a fixed degree `m` of each twist is dual to the global
sections in the complementary twist, via multiplication followed by the trace in twist `s`. The
definition imposes no finiteness hypothesis.

* `powMod` for the twisted sheaves; `powMap`, `powMul` by sections.
* `Trace` (linear), `powDual` the resulting map to the dual,
  `IsDualizing` asserting bijectivity, `HasDuality` asserting existence.
* `powDual'` flexible indexing, `powDual'_powMap` compatibility.

A map `A →+* R.Sections` induces compatible scalar actions on cohomology and sections of the
twists.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence.LineBundle

open Function

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)} (L : LineBundle R)

/-- Sheaf of a tensor power. -/
abbrev powMod (d : ℤ) := (L ^ d).toMod

/-- A global section as a raw section. -/
theorem reg_sections (s : L.toMod.Sections) : L.Reg (fun x => s x ()) :=
  toMod_global.mp s.isGlobal

def sectionOfReg (s : R.Raw) (hs : L.Reg s) : L.toMod.Sections :=
  L.toMod.sheets.mkGlobal s (toMod_global.mpr hs)

@[simp] lemma sectionOfReg_apply (s : R.Raw) (hs : L.Reg s) (x u) :
    L.sectionOfReg s hs x u = s x := rfl

/-- Multiplication by a given regular raw section. -/
def powMap (i j : ℤ) (s : R.Raw) (hs : (L ^ (j - i)).Reg s) :
    (L.powMod i).Hom (L.powMod j) :=
  ModSh.homOfLine s (by
    rw [zpow_sub, mul_comm] at hs
    exact fun x _ => hs x)

@[simp] lemma powMap_apply (i j : ℤ) (s : R.Raw) (hs : (L ^ (j - i)).Reg s)
    (x : X) (a : R x) :
    L.powMap i j s hs x a = s x * a :=
  mul_comm (G := R x) _ _

/-- Multiplication by a given global section. -/
def powMul (i j : ℤ) (s : (L.powMod (j - i)).Sections) :
    (L.powMod i).Hom (L.powMod j) :=
  L.powMap i j _ ((L ^ (j - i)).reg_sections s)

@[simp] lemma powMul_apply (i j : ℤ) (s : (L.powMod (j - i)).Sections) (x : X) (a : R x) :
    L.powMul i j s x a = (show R x from s x ()) * a :=
  L.powMap_apply i j _ ((L ^ (j - i)).reg_sections s) x a

variable {A : Type*} [CommRing A] (α : A →+* R.Sections)

lemma powMul_add (i j : ℤ) (s t : (L.powMod (j - i)).Sections) :
    L.powMul i j (s + t) = L.powMul i j s + L.powMul i j t := by
  exact ModSh.Hom.ext (funext fun x => LinearMap.ext fun a =>
    mul_add (show R x from a) (s x ()) (t x ()))

lemma powMul_smul (i j : ℤ) (c : R.Sections) (s : (L.powMod (j - i)).Sections) :
    L.powMul i j (c • s) =
    (ModSh.smulEnd _ c).comp (L.powMul i j s) := by
  exact ModSh.Hom.ext (funext fun x => LinearMap.ext fun a =>
    mul_left_comm (show R x from a) (c x ()) (s x ()))

/-- Multiplication of sections into cohomology. -/
def powPair (i j m : ℤ) :
    letI := (L.powMod i).scalar α
    letI := (L.powMod j).scalar α
    letI := Module.compHom (L.powMod (j - i)).Sections α
    (L.powMod (j - i)).Sections →ₗ[A] (L.powMod i).H m →ₗ[A] (L.powMod j).H m :=
  letI := (L.powMod i).scalar α
  letI := (L.powMod j).scalar α
  letI := Module.compHom (L.powMod (j - i)).Sections α
  { toFun s := (L.powMul i j s).HLinear α m
    map_add' s t := LinearMap.ext fun x => by
      change (L.powMul i j (s + t)).H m x = _
      rw [powMul_add, ModSh.Hom.add_H]; rfl
    map_smul' c s := LinearMap.ext fun x => by
      change (L.powMul i j (α c • s)).H m x = _
      rw [powMul_smul, ModSh.Hom.comp_H, AddMonoidHom.comp_apply,
        ModSh.smulEnd_H]; rfl }

abbrev Trace (m s : ℤ) : Type _ :=
  letI := (L.powMod s).scalar α
  (L.powMod s).H m →ₗ[A] A

def powDual (m s : ℤ) (tr : L.Trace α m s) (i : ℤ) :
    letI := (L.powMod i).scalar α
    letI := Module.compHom (L.powMod (s - i)).Sections α
    (L.powMod i).H m →ₗ[A] Module.Dual A (L.powMod (s - i)).Sections :=
  letI := (L.powMod i).scalar α
  letI := (L.powMod s).scalar α
  letI := Module.compHom (L.powMod (s - i)).Sections α
  ((LinearMap.llcomp A _ _ _ tr).comp (L.powPair α i s m)).flip

lemma powDual_apply (m s : ℤ) (tr : L.Trace α m s) (i x y) :
    L.powDual α m s tr i x y = tr ((L.powMul i s y).H m x) :=
  rfl

def IsDualizing (m s : ℤ) (tr : L.Trace α m s) : Prop :=
  ∀ i, Bijective (L.powDual α m s tr i)

def HasDuality (m s : ℤ) : Prop :=
  ∃ tr, L.IsDualizing α m s tr

/-- Same map with more flexible indexing. -/
def powDual' (m s : ℤ) (tr : L.Trace α m s) (i j : ℤ) (e : i + j = s) :
    letI := (L.powMod i).scalar α
    letI := Module.compHom (L.powMod j).Sections α
    (L.powMod i).H m →ₗ[A] Module.Dual A (L.powMod j).Sections := by
  obtain rfl : j = s - i := by omega
  exact L.powDual α m s tr i

lemma powDual'_apply (m s : ℤ) (tr : L.Trace α m s) (i j : ℤ) (e : i + j = s) (x y) :
    L.powDual' α m s tr i j e x y =
    tr ((L.powMap i s (fun t => y t ()) (by
      rw [show s - i = j by omega]
      exact (L ^ j).reg_sections y)).H m x) := by
  obtain rfl : j = s - i := by omega
  rfl

/-- Section multiplication transposes under the duality map. -/
lemma powDual'_powMap (m s : ℤ) (tr : L.Trace α m s)
    {i j k l : ℤ} (e : i + j = s) (e' : k + l = s) (a : R.Raw) (ha : (L ^ (k - i)).Reg a)
    (x : (L.powMod i).H m) (y : (L.powMod l).Sections) :
    L.powDual' α m s tr k l e' ((L.powMap i k a ha).H m x) y =
    L.powDual' α m s tr i j e x
      ((L.powMap l j a (by rwa [show j - l = k - i by omega])).sections y) := by
  rw [powDual'_apply, powDual'_apply, ← AddMonoidHom.comp_apply, ← ModSh.Hom.comp_H]
  refine congrArg (fun f : (L.powMod i).Hom (L.powMod s) => tr (f.H m x)) ?_
  refine ModSh.Hom.ext (funext fun t => LinearMap.ext fun r => ?_)
  exact show (show R t from r) * a t * (show R t from y t ()) =
      (show R t from r) * ((show R t from y t ()) * a t) from
    (mul_assoc ..).trans (congrArg _ (mul_comm ..))

end AbcDConjecture.Transcendence.LineBundle
