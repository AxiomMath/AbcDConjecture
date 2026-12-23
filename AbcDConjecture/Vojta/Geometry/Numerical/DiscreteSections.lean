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
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import AbcDConjecture.Vojta.Geometry.Numerical.SectionDimensions
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Transcendence.Geo.ModSh.Sections
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Transcendence.Geo.QC.LineDuality
import AbcDConjecture.Transcendence.Geo.QC.Scalar
import AbcDConjecture.Transcendence.Geo.TopSite.Reg
import AbcDConjecture.Vojta.Geometry.Numerical.ZeroDivisorDegree
import Mathlib.Algebra.Module.Pi
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Data.ENat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Filter.Map
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order

/-!
# Discrete projective schemes and their framed sections

Every stalk assignment on a discrete scheme is regular. A projective scheme of dimension at
most zero over a field is finite and discrete. Over an algebraically closed field the section
dimension of a line on such a scheme is the sum of its local ring lengths.
-/

public section

namespace AbcDConjecture.Vojta.Geometry.Numerical

open _root_.AlgebraicGeometry _root_.CategoryTheory
open AbcDConjecture.AlgebraicGeometry (IsProjective Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (spStalk)
open AbcDConjecture.Transcendence

variable {X : Scheme.{0}}

/-- An arbitrary stalk assignment is a regular section on a discrete scheme. -/
theorem reg_discrete [DiscreteTopology X] (L : Line X) (s : Raw X) : L.Reg s := by
  intro x
  obtain ⟨t, ht, e⟩ := L.sheets.exists_regAt (s x)
  apply ht.congr
  simpa [nhds_discrete, Filter.EventuallyEq]

/-- A projective scheme of dimension at most zero over a field is finite and discrete. -/
theorem discrete_of_dim {k : Type} [Field k] (π : X ⟶ Sp k) [IsProjective π]
    (hdim : topologicalKrullDim X ≤ 0) : DiscreteTopology X ∧ Finite X := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  exact ⟨inferInstance, finite_of_compact_of_discrete⟩

/-- The section dimension on a finite discrete scheme is the sum of the local lengths,
independently of the choice of line. -/
theorem hd_discrete {k : Type} [Field k] [IsAlgClosed k] [Finite X] [DiscreteTopology X]
    (π : X ⟶ Sp k) [IsProjective π] (L : Line X) :
    hd π L = ((∑ᶠ x : X, (Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x)).toNat : ℕ) : ℤ) := by
  let := Fintype.ofFinite X
  let R (x : X) : Type := X.presheaf.stalk x
  let (x : X) : Algebra k (R x) := (spStalk π x).toAlgebra
  let e : S π L.toMod ≃ₗ[k] (∀ x, R x) :=
    { toFun := fun (s : L.toMod.Sections) x => s x ()
      invFun := fun s => L.sectionOfReg s (reg_discrete L s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := finite_S π L.fp
  have := Module.Finite.equiv e
  have (x : X) : Module.Finite k (R x) :=
    Module.Finite.of_surjective _ (LinearMap.proj_surjective (R := k) (φ := R) x)
  rw [hd, h0, e.finrank_eq, Module.finrank_pi_fintype, finsum_eq_sum_of_fintype]
  change (↑(∑ x, Module.finrank k (R x)) : ℤ) =
    ↑(∑ x, (Module.length (R x) (R x)).toNat)
  simp only [length_eq_local k, ENat.toNat_natCast]

end AbcDConjecture.Vojta.Geometry.Numerical
