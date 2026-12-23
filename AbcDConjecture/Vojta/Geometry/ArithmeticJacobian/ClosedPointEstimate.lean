/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Arith.Place.Defs
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LocalPenalty
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
public import AbcDConjecture.Vojta.Geometry.Height.AdelicBound
public import AbcDConjecture.Vojta.Geometry.Height.ClosedPointBound
public import AbcDConjecture.Vojta.Geometry.Height.WeilHeight
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.NumberTheory.NumberField.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Basic
import AbcDConjecture.Transcendence.Geo.Smooth.Defs
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.BirationalDescent
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.LogChartAtlas
import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.OpenBound
public import AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
import AbcDConjecture.Vojta.Geometry.Birational.BigPullback
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.Height.Center
import AbcDConjecture.Vojta.Geometry.Height.LinearSystems
import AbcDConjecture.Vojta.Geometry.Height.Metric
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.Discrepancy
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionFieldExtension
import Mathlib.Algebra.CharP.Algebra
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.EssentialFiniteness

/-!
# Closed-point estimates from a simple normal crossings resolution

The logarithmic Jacobian atlas gives an adelic height bound on the resolution. Descend
it over the isomorphism locus, then take the complement of the resulting open set.
-/

public section

open AlgebraicGeometry CategoryTheory Filter Topology
open AbcDConjecture.AlgebraicGeometry.Scheme (Line pt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (EtaleAt etaleAt)
open AbcDConjecture.Transcendence.Arith (Place)

namespace AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge

private lemma etaleAt_isoLocus {X Y : Scheme.{0}} {f : Y ⟶ X} {y : Y}
    (hy : f y ∈ isoLocus f) : EtaleAt f y := by
  have : Etale ((f ⁻¹ᵁ isoLocus f).ι ≫ f) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact (etaleAt ((f ⁻¹ᵁ isoLocus f).ι ≫ f) ⟨y, hy⟩).of_open

/-- An SNC resolution gives the truncated height estimate away from a proper closed set.
The height estimates follow from bigness of the comparison line and the canonical discrepancy
section, leaving only the moving-place and pullback comparisons for counting. -/
theorem closedPointBound_of_resolution (jac : BoundedDegreeJacobianBound)
    {k : Type} [Field k] [NumberField k]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {π : X ⟶ Spec (.of k)} [IsProper π] [Smooth π] {D : Set X}
    (nc : NC π D) (M : Vojta.CountingModel π)
    {f : Y ⟶ X} [IsProper (f ≫ π)] (bir : Vojta.Birat f)
    (snc : SNC (f ≫ π) (f ⁻¹' D)) (N : Vojta.CountingModel (f ≫ π))
    (hcontact : ∀ {ι : Type} {u : Ultrafilter ι} {F : ι → Type}
      [∀ i, Field (F i)] [∀ i, NumberField (F i)]
      {x : ∀ i, pt Y (F i)} {v : ∀ i, Place (F i)} {c : Y}, IsCenter u x v c →
        Tendsto (fun i => (v i).base) u cofinite → f c ∈ D →
        ∀ᶠ i in u, step (v i) ≤ localCountingValue N (f ⁻¹' D) (x i) (v i))
    {A : Line X} (hBig : Big A) {hK hA : X → ℝ}
    (wA : IsWeil A hA) (wK : IsWeil (logCanonical π D) hK)
    {g : Y → ℝ} (wg : IsWeil (logCanonical (f ≫ π) (f ⁻¹' D)) g)
    (hcnt : ∃ t : ℝ, ∀ {E : Type} [Field E] [NumberField E] (y : pt Y E),
      f y.support ∉ D → |countingValue N (f ⁻¹' D) y -
        countingValue M D (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt f y)| ≤ t)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ D ⊆ Z ∧
      ∃ C : ℝ, ∀ {E : Type} [Field E] [NumberField E] (x : pt X E) [Mono x.hom],
        x.support ∉ Z → Module.finrank ℚ E ≤ r * Module.finrank ℚ k →
          hK x.support ≤
            Vojta.normalizedLogDiscriminant E + countingValue M D x + ε * hA x.support + C := by
  have : IsProper f := IsProper.of_comp f π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have bg := hBig.pull_birat bir
  have wAf := wA.pull f
  have := snc.smooth
  obtain ⟨s, hs, hu⟩ := canonicalSpec.discrepancy f nc snc (constRdim π) (constRdim (f ≫ π))
  obtain ⟨q, hq⟩ := (wg.div (wK.pull f)).lower centerSpec (f ≫ π) hs
  let : CharZero Y.functionField := charZero_of_injective_ringHom (spFn (f ≫ π)).injective
  let := (spFn (f ≫ π)).toAlgebra
  have := essFiniteType_spFn (f ≫ π)
  have := Algebra.EssFiniteType.comp ℚ k Y.functionField
  obtain ⟨T⟩ := atlas_of_snc snc
  have hg := generic_avoid snc.isClosed (Set.nonempty_compl.mp snc.dense_compl.nonempty)
  have hY : Bound N (f ⁻¹' D) g (fun y => hA (f y)) (r * Module.finrank ℚ k) ε :=
    bound_of_atlas jac N snc.isClosed hg T (centerSpec.exists_center (f ≫ π))
      hcontact wg (wAf.lower_big centerSpec (f ≫ π) bg) (fun _ ht => by
        obtain ⟨Z, hZ, hne, n, hn, B, hb⟩ := wAf.eval_big centerSpec (f ≫ π) bg ht
        exact ⟨Z, hZ, hne, n, hn, B, hb⟩) _ hε
  exact (push_bound nc.isClosed nc.dense_compl.nonempty M bir N
    ⟨q, fun y hy => hq y (hu y.support (etaleAt_isoLocus hy))⟩ hcnt hY).closedExceptional

end AbcDConjecture.Vojta.Geometry.ArithmeticJacobian.Bridge
