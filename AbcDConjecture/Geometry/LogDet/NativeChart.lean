/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Transcendence.Geo.Smooth.Rdim
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
public import AbcDConjecture.Vojta.Statements
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Geometry.LogDet.BoundaryUnits
import AbcDConjecture.Geometry.LogDet.ChartFunctions
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.RingCriterion
import AbcDConjecture.Transcendence.Geo.Smooth.RingDefs
import AbcDConjecture.Vojta.Geometry.Logarithmic.Chart
import AbcDConjecture.Vojta.Geometry.Logarithmic.Monomial
import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterCharts
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Ideal.Span

/-! # Local logarithmic charts and factorization off the boundary -/

public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (rdim)
open AbcDConjecture.Vojta.Geometry (IsLogChart NC spOs)

namespace AbcDConjecture.LogDet

/-- At any point of a smooth scheme over a perfect field, a simple normal crossings
boundary admits a logarithmic chart with an ordinary differential basis. Nonzero germs
invertible off the boundary are associated to monomials in the chart coordinates. -/
theorem exists_native_chart {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}}
    (π : X ⟶ Spec (.of k)) [Smooth π] (Δ : X.IdealSheafData)
    (hΔ : Vojta.HasSimpleNormalCrossings Δ) (p : X) {d : ℕ} (hn : rdim π p = d) :
    letI := (spOs π p).toAlgebra
    ∃ z : Fin d → X.presheaf.stalk p, IsLogChart π Δ.support p z ∧
      ∃ e : Module.Basis (Fin d) (X.presheaf.stalk p) (KaehlerDifferential k (X.presheaf.stalk p)),
        (∀ i, e i = KaehlerDifferential.D k (X.presheaf.stalk p) (z i)) ∧
        (∀ i, unitOff Δ p (z i) ∧ z i ≠ 0) ∧
        ∀ f : X.presheaf.stalk p, unitOff Δ p f → f ≠ 0 →
          ∃ n : Fin d → ℕ, Associated f (∏ i, z i ^ n i) := by
  let := (spOs π p).toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨z, hz⟩ := Vojta.Geometry.exists_logChart_of_crossing π (hΔ p) hn
  have hc := (Sp.chart_iff.mp hz.chart).2
  change AbcDConjecture.RingHom.FormalChart (algebraMap k (X.presheaf.stalk p)) z at hc
  have hprod : Vojta.idealAt Δ p = Ideal.span {∏ i, z i} :=
    (Vojta.Geometry.crossing_stalk_eq_reduced π (hΔ p)).trans hz.eqn
  refine ⟨z, hz, hc.basis, hc.basis_apply, ?_, ?_⟩
  · intro i
    refine ⟨unitOff_of_idealAt_le_span Δ p ?_, hz.ne_zero i⟩
    rw [hprod, Ideal.span_singleton_le_span_singleton]
    exact Finset.dvd_prod_of_mem z (Finset.mem_univ i)
  · intro f hf _
    have hNC : NC π Δ.support := by
      intro x
      obtain ⟨Y, g, hg, hx, hSNC, _⟩ := Vojta.Geometry.exists_open_snc_of_crossing π (hΔ x)
      let _ : IsOpenImmersion g := hg
      exact ⟨Y, g, inferInstance, hx, hSNC⟩
    obtain ⟨s, hReg, rfl, hEventually⟩ := (unitOff_iff_exists_raw Δ f).mp hf
    exact IsLogChart.monomial hz hNC (s := s) hReg hEventually

end AbcDConjecture.LogDet
