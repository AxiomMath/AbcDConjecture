/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.LineBundle.RationalSections
public import AbcDConjecture.Vojta.Geometry.Numerical.ResidueTheorem
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.Topology.KrullDimension
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-!
# Local rings and residues on projective curves

The local rings of an integral projective curve over an algebraically closed field supply
Tate's finite-codimension local data. Rational functions are regular away from finitely
many points, so the diagonal map to principal parts is defined.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Vojta.Geometry.NumericalDimension

open _root_.AlgebraicGeometry CategoryTheory Filter Topology
open AbcDConjecture
open AbcDConjecture.AlgebraicGeometry (Sp IsProjective)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.Transcendence.LineBundle
open scoped ENat

/-- An integral projective curve over a field. -/
structure Curve (k : Type) [Field k] where
  C : Scheme.{0}
  [integral : IsIntegral C]
  π : C ⟶ Sp k
  [projective : IsProjective π]
  dim : topologicalKrullDim C = 1

namespace Curve

attribute [instance] integral projective

variable {k : Type} [Field k] (X : Curve k)

scoped instance : Algebra k X.C.functionField := (spFn X.π).toAlgebra
scoped instance (x : X.C) : Algebra k (X.C.presheaf.stalk x) := (spOs X.π x).toAlgebra

/-- The raw scalar function has the expected generic value. -/
theorem atGen_spCoord (c : k) : X.C.atGen (X.π.spCoord c) = algebraMap k X.C.functionField c := by
  rw [X.C.atGen_apply, X.π.spCoord_apply]
  rfl

local instance : IsProper X.π := IsProjective.isProper X.π

local instance : IsLocallyNoetherian X.C := LocallyOfFiniteType.isLocallyNoetherian X.π

local instance : AlgebraicGeometry.IsNoetherian X.C where
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace X.π

private theorem krullDim_eq : Order.krullDim X.C = (1 : WithBot ℕ∞) :=
  (Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints).symm.trans X.dim

/-- All points other than the generic point have height zero in the specialization order. -/
theorem height {x : X.C} (hx : x ≠ genericPoint X.C) : Order.height x = 0 := by
  have h : x < genericPoint X.C := lt_iff_le_not_ge.mpr
    ⟨genericPoint_specializes x, fun e => hx
      (Specializes.antisymm e (genericPoint_specializes x)).eq⟩
  have le_one (y : X.C) : Order.height y ≤ 1 :=
    WithBot.coe_le_coe.mp ((Order.height_le_krullDim y).trans_eq X.krullDim_eq)
  have h' := Order.height_strictMono h ((le_one x).trans_lt ENat.one_lt_top)
  simpa using h'.trans_le (le_one _)

/-- Every nongeneric point of a curve is closed. -/
theorem closed {x : X.C} (hx : x ≠ genericPoint X.C) : IsClosed {x} := by
  have h := Order.height_eq_zero.mp (X.height hx)
  refine isClosed_of_closure_subset fun y hy => ?_
  have e : y ≤ x := specializes_iff_mem_closure.mpr hy
  exact (Specializes.antisymm e (h e)).eq.symm

/-- Every neighborhood of the generic point has finite complement. -/
theorem nhds_generic : cofinite ≤ 𝓝 (genericPoint X.C) := by
  intro s hs
  obtain ⟨u, sub, op, hu⟩ := mem_nhds_iff.mp hs
  apply mem_of_superset _ sub
  obtain ⟨S, fin, cl, irr, eq⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible op.isClosed_compl
  change uᶜ.Finite
  rw [eq]
  refine fin.sUnion fun t ht => ?_
  have g := (irr t ht).isGenericPoint_genericPoint (cl t ht)
  rw [← g.def, (X.closed _).closure_eq]
  · exact Set.finite_singleton _
  · intro e
    exact (show genericPoint X.C ∈ uᶜ from by rw [eq, ← e]; exact ⟨t, ht, g.mem⟩) hu

/-- A cofinite condition true at the generic point holds on each punctured neighborhood. -/
theorem near (P : X.C → Prop) (h : ∀ᶠ y in cofinite, P y)
    (hη : P (genericPoint X.C)) (x : X.C) :
    ∀ᶠ y in 𝓝 x, x ≠ y → P y := by
  have hf : {y | ¬ (x ≠ y → P y)}.Finite :=
    h.mono fun y hy _ => hy
  have hc : IsClosed {y | ¬ (x ≠ y → P y)} := by
    simpa only [Set.biUnion_of_singleton] using hf.isClosed_biUnion
      (fun y hy => X.closed (x := y) (by rintro rfl; exact hy fun _ => hη))
  exact mem_of_superset (hc.isOpen_compl.mem_nhds (by simp)) fun _ h => not_not.mp h

variable [IsAlgClosed k]
open IsLocalRing

/-- A nonzero principal quotient has the same length over the base and the stalk. -/
theorem length_eq (x : X.C) (s : X.C.presheaf.stalk x) (hs : s ≠ 0) :
    Module.length k (X.C.presheaf.stalk x ⧸ Ideal.span {s}) =
      Module.length (X.C.presheaf.stalk x) (X.C.presheaf.stalk x ⧸ Ideal.span {s}) := by
  rw [length_restrictScalars k (X.C.presheaf.stalk x)]
  by_cases hx : x = genericPoint X.C
  · subst x
    have h : IsUnit s := show @IsUnit X.C.functionField _ s from isUnit_iff_ne_zero.mpr hs
    rw [Ideal.span_singleton_eq_top.mpr h, Module.length_eq_zero, zero_mul]
  let e := residueFieldIsoBase X.π x (X.closed hx)
  have eqMap : e.inv.hom = algebraMap k (ResidueField (X.C.presheaf.stalk x)) := by
    change (Spec.preimage (X.C.fromSpecResidueField x ≫ X.π)).hom = _
    rw [Scheme.fromSpecResidueField, Category.assoc, Spec.preimage_comp, Spec.preimage_map]
    rfl
  have surj : Function.Surjective (algebraMap k (ResidueField (X.C.presheaf.stalk x))) :=
    eqMap ▸ (ConcreteCategory.bijective_of_isIso e.inv).2
  have eq : Module.length (ResidueField k) (ResidueField (X.C.presheaf.stalk x)) = 1 :=
    (Module.length_eq_of_surjective (residue_surjective (R := k))).symm.trans
      ((Module.length_eq_of_surjective surj).trans (Module.length_eq_one _ _))
  rw [eq, mul_one]

/-- A nonzero principal quotient of a local ring of the curve is finite-dimensional. -/
theorem fin (x : X.C) (s : X.C.presheaf.stalk x) (hs : s ≠ 0) :
    FiniteDimensional k (X.C.presheaf.stalk x ⧸ Ideal.span {s}) := by
  have : Ring.KrullDimLE 1 (X.C.presheaf.stalk x) := krullDimLE_of_coheight_le
    (WithBot.coe_le_coe.mp ((Order.coheight_le_krullDim x).trans_eq X.krullDim_eq))
  have h : IsFiniteLength k (X.C.presheaf.stalk x ⧸ Ideal.span {s}) := by
    rw [← Module.length_ne_top_iff, X.length_eq x s hs, Module.length_ne_top_iff]
    exact isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero hs)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1
  infer_instance

/-- The actual local ring embedded in the rational function field. -/
def loc (x : X.C) : Local k X.C.functionField where
  R := X.C.presheaf.stalk x
  j := { algebraMap (X.C.presheaf.stalk x) X.C.functionField with
    commutes' := toFn_spOs X.π x }
  inj := IsFractionRing.injective _ _
  den a := by
    obtain ⟨⟨t, s⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (X.C.presheaf.stalk x)) a
    refine ⟨s, nonZeroDivisors.ne_zero s.property, t, ?_⟩
    rw [mul_comm]
    exact e.symm
  fin := X.fin x

/-- Regularity for the unit line is membership in the image of the local ring. -/
theorem reg (x : X.C) (a : X.C.functionField) :
    (1 : X.C.Line).Regular x a ↔ a ∈ Set.range (X.loc x).j := regular_one

/-- Any rational function is regular at all but finitely many points. -/
theorem cof (a : X.C.functionField) : ∀ᶠ x in cofinite, a ∈ Set.range (X.loc x).j :=
  X.nhds_generic ((regular_genericPoint 1 a).eventually.mono fun x hx => (X.reg x a).mp hx)

/-- Diagonal map to the direct sum of spaces of principal parts. -/
def diag := pp X.loc X.cof

end Curve

end AbcDConjecture.Vojta.Geometry.NumericalDimension
