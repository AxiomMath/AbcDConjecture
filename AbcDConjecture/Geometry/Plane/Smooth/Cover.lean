/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.Plane.ChartDefs
public import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The standard affine open cover of the signed surface -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace AbcDConjecture.Plane

variable {K : Type} [Field K] {n : ℕ} {a : Fin 4 → Kˣ}

instance {i : Fin 4} (c : ChartPresentation n a i) : IsOpenImmersion c.ι := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom c.equiv.toRingHom) ≫
    Proj.awayι (signedSurfaceGrading n a) (coordClass n a i) (coordClass_mem i) Nat.one_pos)
  have : IsIso (Spec.map (CommRingCat.ofHom c.equiv.toRingHom)) := by
    change IsIso (Spec.map c.equiv.toCommRingCatIso.hom)
    infer_instance
  exact IsOpenImmersion.comp _ _

private theorem chart_range {i : Fin 4} (c : ChartPresentation n a i) :
    c.ι.opensRange = Proj.basicOpen (signedSurfaceGrading n a) (coordClass n a i) := by
  let e := Spec.map (CommRingCat.ofHom c.equiv.toRingHom)
  let g := Proj.awayι (signedSurfaceGrading n a) (coordClass n a i) (coordClass_mem i) Nat.one_pos
  have : IsIso e := by
    change IsIso (Spec.map c.equiv.toCommRingCatIso.hom)
    infer_instance
  have : IsOpenImmersion (e ≫ g) := IsOpenImmersion.comp _ _
  change (e ≫ g).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Proj.opensRange_awayι _ _ _ _

private theorem chart_sSup_eq_top :
    ⨆ i, Proj.basicOpen (signedSurfaceGrading n a) (coordClass n a i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, coordClass_mem i⟩) ?_
  apply top_le_iff.mp
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  let A := signedSurfaceGrading n a
  let q := signedSurfaceQuotient n a
  change q p ∈ Algebra.adjoin (A 0) (Set.range (coordClass n a))
  induction p using MvPolynomial.induction_on with
  | C b =>
    let r : A 0 := ⟨q (C b), q.map_mem (isHomogeneous_C _ b)⟩
    exact Subalgebra.algebraMap_mem _ r
  | add p q' hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The chart presentations give an affine open cover of the signed surface. -/
@[expose] def signedSurfaceChartCover (charts : ∀ i, ChartPresentation n a i) :
    (signedSurface n a).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 4)
    (fun i ↦ Spec (.of (SurfaceChartRing n a i))) (fun i ↦ (charts i).ι) (by
      intro x
      have hx : x ∈ ⨆ i, (charts i).ι.opensRange := by
        simp only [chart_range]
        change (x : Proj (signedSurfaceGrading n a)) ∈
          (⨆ i, Proj.basicOpen (signedSurfaceGrading n a) (coordClass n a i))
        rw [chart_sSup_eq_top]
        trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      obtain ⟨y, hy⟩ := hi
      exact ⟨i, y, hy⟩)
    (fun i ↦ inferInstanceAs (IsOpenImmersion (charts i).ι))

end AbcDConjecture.Plane
