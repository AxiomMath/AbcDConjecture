/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Statements
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.Line
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Variety
import AbcDConjecture.Vojta.Geometry.LineBundle.BaseChange
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.Discrepancy
import AbcDConjecture.Vojta.Geometry.Logarithmic.ParameterComparison
import AbcDConjecture.Vojta.Geometry.Logarithmic.SimpleCrossings
import AbcDConjecture.Vojta.Geometry.OpenHeight.SlopeDescent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.FieldTheory.Perfect
import Mathlib.Topology.Neighborhoods

/-!
# Descent of rational effectivity for the open height bound

Rational effectivity of the log canonical twist on a clopen component of a scalar extension implies
rational effectivity on the original resolution. For the reduced inverse boundary the log canonical
line pulls back, and sections on the component extend by zero to the scalar extension.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap comp_lineMap isUnit_rawMap)
open AbcDConjecture.Transcendence.LineBundle

namespace AbcDConjecture.Vojta.Geometry.OpenHeight

private theorem eff_of_component {C P : Scheme.{0}} (j : C ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (A : Line P) (h : Eff (lineMap j A)) : Eff A := by
  classical
  obtain ⟨s, hs, x, hx⟩ := h
  obtain ⟨t, ht, rfl⟩ := exists_of_reg_pull j hs
  let u : Raw P := fun y ↦ if y ∈ Set.range j then t y else 0
  refine ⟨u, ?_, j x, ?_⟩
  · intro y
    by_cases hy : y ∈ Set.range j
    · exact (ht hy).congr (Filter.mem_of_superset (j.isOpenEmbedding.isOpen_range.mem_nhds hy)
        fun _ hz ↦ (ite_eq_left hz).symm)
    · exact (AbcDConjecture.Transcendence.LineBundle.regAt_zero A y).congr
        (Filter.mem_of_superset (j.isClosedMap.isClosed_range.isOpen_compl.mem_nhds hy)
          fun _ hz ↦ (ite_eq_right hz).symm)
  · simpa only [u, ite_eq_left (Set.mem_range_self x)] using (isUnit_rawMap j t x).mp hx

/-- A section on a clopen component extends by zero, retaining its unit value there. -/
public theorem qEff_of_component {C P : Scheme.{0}} (j : C ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (A : Line P) (h : QEff (lineMap j A)) : QEff A := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, hn, eff_of_component j (A ^ n) (by rwa [map_pow])⟩

section Resolution

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y V X' P : Scheme.{0}} {π : X ⟶ Spec (.of K)} {D : Set X}
    {i : Y ⟶ X} {f : V ⟶ Y} {qX : X' ⟶ X} {π' : X' ⟶ Spec (.of L)}
    {q : P ⟶ V} {g : P ⟶ X'}

/-- The geometric log canonical line on an open part of the scalar extension of a resolution
is the pullback of the source log canonical line. The boundary is the actual inverse image
of the original closed boundary. -/
public theorem component_logCanonical_pull [PerfectField K]
    (sq : IsPullback qX π' π (Spec.algebraMap K L))
    (sq' : IsPullback q g (f ≫ i) qX) (hD : IsClosed D)
    (hf : Resolution (i ≫ π) (i ⁻¹' D) f) (U : P.Opens) :
    (logCanonical ((U.ι ≫ g) ≫ π') ((U.ι ≫ g) ⁻¹' (qX ⁻¹' D))).Isomorphic
      (lineMap (U.ι ≫ q) (logCanonical (f ≫ i ≫ π) (f ⁻¹' (i ⁻¹' D)))) := by
  have := hf.1
  have := hf.2.1
  have pb := sq'.paste_vert sq
  rw [Category.assoc] at pb
  have : Smooth (g ≫ π') := MorphismProperty.of_isPullback (P := @Smooth) pb inferInstance
  have hnc : NC (f ≫ i ≫ π) (f ⁻¹' (i ⁻¹' D)) :=
    (nc_iff_parameterNC (π := f ≫ i ≫ π)).mpr
      ⟨(hD.preimage i.continuous).preimage f.continuous,
        Comparison.normalCrossings_of_simple hf.2.2.2.2⟩
  have hr := constRdim (f ≫ i ≫ π)
  have eD : U.ι ⁻¹' (q ⁻¹' (f ⁻¹' (i ⁻¹' D))) = (U.ι ≫ g) ⁻¹' (qX ⁻¹' D) := by
    change (U.ι ≫ q ≫ f ≫ i) ⁻¹' D = (U.ι ≫ g ≫ qX) ⁻¹' D
    rw [sq'.w]
  rw [Category.assoc, ← eD, comp_lineMap, MonoidHom.comp_apply]
  exact (canonicalSpec.logCanonical_precomp U.ι (hnc.baseChange pb) (hr.baseChange pb)).trans
    ((canonicalSpec.logCanonical_baseChange pb hnc hr).pull U.ι)

/-- Rational effectivity of the log canonical twist descends from a clopen component via flat base
change of sections. -/
public theorem qEff_resolution_of_component [PerfectField K]
    (sq : IsPullback qX π' π (Spec.algebraMap K L))
    (sq' : IsPullback q g (f ≫ i) qX) (hD : IsClosed D)
    (hf : Resolution (i ≫ π) (i ⁻¹' D) f) (U : P.Opens) [IsClosedImmersion U.ι]
    (H : Line X) (a b : ℕ)
    (he : QEff (logCanonical ((U.ι ≫ g) ≫ π') ((U.ι ≫ g) ⁻¹' (qX ⁻¹' D)) ^ b /
      lineMap (U.ι ≫ g) (lineMap qX H) ^ a)) :
    QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' (i ⁻¹' D)) ^ b / lineMap (f ≫ i) H ^ a) := by
  have pb := sq'.paste_vert sq
  rw [Category.assoc] at pb
  have := (Comparison.projective_iff _).mp hf.2.2.1
  have := AbcDConjecture.AlgebraicGeometry.IsProjective.isProper (f ≫ i ≫ π)
  have := QuasiCompact.compactSpace_of_compactSpace (f ≫ i ≫ π)
  have := quasiSeparatedSpace_of_quasiSeparated (f ≫ i ≫ π)
  apply (qEff_baseChange_iff _ pb).mp
  apply qEff_of_component U.ι
  have eH : lineMap (U.ι ≫ g) (lineMap qX H) = lineMap (U.ι ≫ q) (lineMap (f ≫ i) H) := by
    rw [← MonoidHom.comp_apply, ← comp_lineMap, Category.assoc, ← sq'.w, ← Category.assoc,
      comp_lineMap, MonoidHom.comp_apply]
  have e := (component_logCanonical_pull sq sq' hD hf U).pow b
  rw [eH, div_eq_mul_inv] at he
  have he' := he.of_isomorphic (e.mul (Isomorphic.refl _))
  simpa only [comp_lineMap, MonoidHom.comp_apply, div_eq_mul_inv, map_mul, map_pow, map_inv]
    using he'

/-- To get rational effectivity on the source resolution it suffices to prove genuine
rational effectivity on the tested geometric resolutions. A dominating clopen component
of the scalar extension is one of these tests. -/
public theorem qeff_ext [CharZero K] [Algebra.IsAlgebraic K L] [IsProper π]
    (sq : IsPullback qX π' π (Spec.algebraMap K L)) (hD : IsClosed D)
    (H : Line X) (a b : ℕ) [Nontrivial Y] [IsClosedImmersion i]
    (hi : i ⁻¹' (qX '' exceptionalUnion π' (qX ⁻¹' D)) ≠ Set.univ)
    (hf : Resolution (i ≫ π) (i ⁻¹' D) f) (sq' : IsPullback q g (f ≫ i) qX)
    (hgeom : ∀ {Z W : Scheme.{0}} (j : Z ⟶ X'), Tested π' (qX ⁻¹' D) j →
      ∀ r : W ⟶ Z, Resolution (j ≫ π') (j ⁻¹' (qX ⁻¹' D)) r →
        QEff (logCanonical (r ≫ j ≫ π') (r ⁻¹' (j ⁻¹' (qX ⁻¹' D))) ^ b /
          lineMap (r ≫ j) (lineMap qX H) ^ a)) :
    QEff (logCanonical (f ≫ i ≫ π) (f ⁻¹' (i ⁻¹' D)) ^ b / lineMap (f ≫ i) H ^ a) := by
  obtain ⟨U, hU, _, _, htest, hr, _, _⟩ := exists_tested_component sq hD i hi hf sq'
  let l := U.ι ≫ g
  have he := hgeom l.imageι htest l.toImage hr
  rw [← Category.assoc, l.toImage_imageι] at he
  exact qEff_resolution_of_component sq sq' hD hf U H a b he

end Resolution

/-- Rational effectivity on the geometric resolution component over the algebraic closure descends
to the source resolution. -/
public theorem qEff_resolution_of_geometric {K : Type} [Field K] [CharZero K]
    {X Y V : Scheme.{0}} (π : X ⟶ Spec (.of K)) [IsProper π] {D : Set X} (hD : IsClosed D)
    (H : Line X) (a b : ℕ) [Nontrivial Y] (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i ⁻¹' exceptionalLocus π D ≠ Set.univ) {f : V ⟶ Y}
    (hf : Resolution (i ≫ π) (i ⁻¹' D) f)
    (hgeom :
      let e := Spec.algebraMap K (AlgebraicClosure K)
      let p := pullback.fst π e
      let π' := pullback.snd π e
      ∀ {Z W : Scheme.{0}} (j : Z ⟶ pullback π e), Tested π' (p ⁻¹' D) j →
        ∀ r : W ⟶ Z, Resolution (j ≫ π') (j ⁻¹' (p ⁻¹' D)) r →
          QEff (logCanonical (r ≫ j ≫ π') (r ⁻¹' (j ⁻¹' (p ⁻¹' D))) ^ b /
            lineMap (r ≫ j) (lineMap p H) ^ a)) :
    QEff (logCanonical ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D) ^ b / lineMap (f ≫ i) H ^ a) := by
  rw [Category.assoc]
  exact qeff_ext (IsPullback.of_hasPullback π (Spec.algebraMap K (AlgebraicClosure K)))
    hD H a b hi hf (IsPullback.of_hasPullback _ _) hgeom

end AbcDConjecture.Vojta.Geometry.OpenHeight
