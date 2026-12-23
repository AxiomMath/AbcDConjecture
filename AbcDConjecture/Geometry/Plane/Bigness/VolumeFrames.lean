/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.Bigness.UniformizerFrame
public import AbcDConjecture.Vojta.Geometry.Logarithmic.LocalFormula
public import AbcDConjecture.Transcendence.Geo.Smooth.DimensionSmooth
public import AbcDConjecture.Vojta.Geometry.Scheme.GenericSections
import Mathlib.LinearAlgebra.Determinant

/-!
# Differential coordinates in the framed canonical line

In rank one, determinant volume identifies a rational differential with a scalar. Each uniformizer
differential is a local unit frame in this identification.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Topology Filter
open AbcDConjecture.Vojta.Unbounded.Four AbcDConjecture.Vojta.Geometry
open AbcDConjecture.AlgebraicGeometry.Scheme (Raw atGen)
open AbcDConjecture.Transcendence

namespace AbcDConjecture.Plane

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X]

/-- In the framed interpretation of the canonical line, volumes define an injective generic
coordinate on differentials and give unit frames at the local differentials of uniformizers. -/
theorem exists_canonicalVolume_frame (π : X ⟶ Spec (.of k)) [Smooth π]
    (hdim : topologicalKrullDim X = 1) :
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
    IsCurve k (X.functionField : Type) →
    ∃ c : KaehlerDifferential k X.functionField →ₗ[X.functionField] X.functionField,
      Function.Injective c ∧ ∀ (p : X) (P : Place k X.functionField) (z : X.functionField),
        (∀ a : X.functionField,
          P.Reg a ↔ a ∈ Set.range (algebraMap (X.presheaf.stalk p) X.functionField)) →
        P.ord z = 1 →
        ∃ u : (AbcDConjecture.AlgebraicGeometry.Scheme.Raw X)ˣ, (canonical π).RegAt p u.val ∧
          atGen X u.val = c (KaehlerDifferential.D k X.functionField z) := by
  let : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra
  intro hc
  let : IsCurve k (X.functionField : Type) := hc
  have h : SmoothN π 1 := ⟨inferInstance, fun p ↦ by
    exact_mod_cast (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.rdim_eq_dim π p).trans hdim⟩
  have hg := h.genericVolume_det
  rw [spFn_eq] at hg
  obtain ⟨b, d, hd, hb⟩ := hg
  let c := d • b.coord 0
  have hc' (z : X.functionField) : h.genericVolume (fun _ ↦ z) =
      c (KaehlerDifferential.D k X.functionField z) := by
    rw [hb, Module.Basis.det_apply, Matrix.det_fin_one]
    rfl
  refine ⟨c, ?_, ?_⟩
  · intro v w he
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact mul_left_cancel₀ hd.ne_zero he
  · intro p P z hr hz
    obtain ⟨a, ha, hgen⟩ := smooth_curve_uniformizer_frame π p hc P z hr hz
    let : Algebra k (X.presheaf.stalk p) := (curveStalkBaseHom π p).hom.toAlgebra
    have hp := h.volume_det p
    rw [spOs_eq] at hp
    obtain ⟨bp, dp, hdp, hbp⟩ := hp
    have hv : IsUnit (h.volume p (fun _ ↦ a)) := by
      rw [hbp, Module.Basis.det_apply, Matrix.det_fin_one]
      apply hdp.mul
      change IsUnit (bp.coord 0 (KaehlerDifferential.D k (X.presheaf.stalk p) a))
      obtain ⟨m, hm⟩ := hgen.surjective (bp 0)
      have hm' := congrArg (bp.coord 0) hm
      rw [LinearMap.toSpanSingleton_apply, map_smul, Module.Basis.coord_apply, smul_eq_mul] at hm'
      exact isUnit_iff_dvd_one.mpr ⟨m, by simpa [mul_comm] using hm'.symm⟩
    obtain ⟨s, hs, rfl⟩ := AbcDConjecture.AlgebraicGeometry.Scheme.exists_regAt X a
    let v : Raw X := fun y ↦ h.volume y (fun _ ↦ s y)
    have hv' : (canonical π).RegAt p v := h.cot.regAt_volume
      (fun _ ↦ cotangent.regAt_dx π hs)
    obtain ⟨u, hu, he⟩ := exists_unit_frame (canonical π) hv
    have hh := Sheets.RegAt.eventuallyEq hu hv' he
    have hη : genericPoint X ⤳ p := genericPoint_specializes p
    have hg : atGen X u.val = atGen X v := (hh.filter_mono hη).self_of_nhds
    refine ⟨u, hu, hg.trans ?_⟩
    have hsz : atGen X s = z := hs.toFn.symm.trans ha
    change h.genericVolume (fun _ ↦ atGen X s) = c (KaehlerDifferential.D k X.functionField z)
    rw [hsz, hc']

end AbcDConjecture.Plane
