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
public import AbcDConjecture.Transcendence.Geo.Smooth.Defs
public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalGenerator
public import AbcDConjecture.Vojta.Statements
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Kaehler.Basic
import AbcDConjecture.Geometry.LogDet.PresentedFrame
import AbcDConjecture.Geometry.LogDet.SectionFrames
import AbcDConjecture.Vojta.Comparison.Presentation
import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalFormula
import AbcDConjecture.Vojta.Geometry.Logarithmic.NormalCrossings
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterCharts
import AbcDConjecture.Vojta.Geometry.Logarithmic.Reduced
import AbcDConjecture.Vojta.Geometry.Scheme.FunctionField
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Sober

/-! # Generic volume in the presented log canonical line

The log-chart determinant formula over a Cartier boundary yields one generic alternating
volume which generates the native stalk line on every log chart.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (rdim)
open AbcDConjecture.Vojta

namespace AbcDConjecture.LogDet

/-- One generic volume simultaneously sends the logarithmic derivatives of every chart
of the boundary to a generator of the presented log canonical stalk. -/
theorem exists_chart_volume {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {V : Scheme.{0}} [IsIntegral V] (π : V ⟶ Spec (.of k)) [Smooth π]
    (Δ : V.IdealSheafData) (hΔ : Vojta.HasSimpleNormalCrossings Δ)
    {A : V.Modules} (e : A ≅ Geometry.Bridge.sheaf (Geometry.logCanonical π Δ.support)) {d : ℕ} :
    letI := fieldScalars π
    let F := V.functionField
    Module.Basis (Fin d) F (KaehlerDifferential k F) →
      (∀ p : V, rdim π p = d) ∧
      ∃ vol : (KaehlerDifferential k F) [⋀^Fin d]→ₗ[F] (A.presheaf.stalk (genericPoint V)),
        ∀ (p : V) (z : Fin d → V.presheaf.stalk p) (_ : Geometry.IsLogChart π Δ.support p z)
          (a : frameCoord A p),
          let m := algebraMap (V.presheaf.stalk p) F
          ∃ u : (V.presheaf.stalk p)ˣ,
            vol (fun i ↦ (m (z i))⁻¹ • KaehlerDifferential.D k F (m (z i))) =
              m (u : V.presheaf.stalk p) • genericOfStalk A p (a.symm 1) := by
  dsimp only
  let _ := fieldScalars π
  let F := V.functionField
  intro b
  have hNC : Geometry.NC π Δ.support := by
    intro p
    obtain ⟨Y, f, hf, hp, hSNC, _⟩ := Geometry.exists_open_snc_of_crossing π (hΔ p)
    let _ : IsOpenImmersion f := hf
    exact ⟨Y, f, inferInstance, hp, hSNC⟩
  let _ : Nonempty (⊤ : V.Opens) := ⟨⟨genericPoint V, trivial⟩⟩
  have halg : (Geometry.spFn π).toAlgebra = fieldScalars π :=
    congrArg RingHom.toAlgebra (Geometry.spFn_eq π)
  have hchart := Geometry.chartGenerator_of_cartier (π := π) hNC.isCartier
  rw [halg] at hchart
  obtain ⟨n, b₀, c, hrank, _, hgen⟩ := hchart
  have hn : n = d := by
    simpa only [Fintype.card_fin] using
      (Module.finrank_eq_card_basis b₀).symm.trans (Module.finrank_eq_card_basis b)
  subst n
  let C := Comparison.coord e (genericPoint V)
  let vol := C.symm.toLinearMap.compAlternatingMap (c • b₀.det)
  refine ⟨hrank, vol, ?_⟩
  intro p z hz a
  let m := algebraMap (V.presheaf.stalk p) F
  let y := fun i ↦ (m (z i))⁻¹ • KaehlerDifferential.D k F (m (z i))
  obtain ⟨u, hu, he⟩ := hgen p z hz
  let v := (Comparison.coord e p).symm (u.val p)
  have hvol : vol y = genericOfStalk A p v := by
    apply C.injective
    change C (C.symm (c * b₀.det y)) = C (genericOfStalk A p v)
    rw [C.apply_symm_apply]
    exact he.symm.trans (presented_frame_generic e p u hu).symm
  have hp : IsUnit (u.val p) :=
    u.isUnit.map (Pi.evalRingHom (fun x : V ↦ (V.presheaf.stalk x : Type)) p)
  let σ := (Comparison.coord e p).symm.trans a
  have hσ (r : V.presheaf.stalk p) : σ r = r * σ 1 := by
    simpa only [smul_eq_mul, mul_one] using σ.map_smul r 1
  have hσ_unit : IsUnit (σ 1) := isUnit_iff_dvd_one.mpr
    ⟨σ.symm 1, by simpa only [LinearEquiv.apply_symm_apply, mul_comm] using hσ (σ.symm 1)⟩
  have hv : IsUnit (a v) := by
    change IsUnit (σ (u.val p))
    rw [hσ]
    exact hp.mul hσ_unit
  obtain ⟨w, hw⟩ := hv
  exact ⟨w, hvol.trans (by rw [hw]; exact generic_frame_smul p a v)⟩

end AbcDConjecture.LogDet
