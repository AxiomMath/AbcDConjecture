/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.ChartHeight
public import AbcDConjecture.Vojta.Geometry.Height.ModelHeight
public import AbcDConjecture.Vojta.Comparison.HermitianContinuity
public import AbcDConjecture.Vojta.Comparison.Representation
public import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Vojta.Comparison.Frames
import AbcDConjecture.Vojta.Geometry.Height.Archimedean
import AbcDConjecture.Vojta.Geometry.Height.Formula
import AbcDConjecture.Vojta.Geometry.Height.Center
public import AbcDConjecture.Vojta.Geometry.Comparison.TensorProduct

/-! # Exact comparison of the two height formulas

Each finite place is compared using a frame at the valuative extension *over the uncompleted
field*. The weighted archimedean terms agree at every embedding with the scale of the actual
metric. The two sums therefore agree for each nonzero fibre vector, without a bounded error.
-/

open AlgebraicGeometry CategoryTheory NumberField
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw pt)
open AbcDConjecture.Transcendence.Arith (FinPlace)

namespace AbcDConjecture.Vojta.Comparison

open Geometry (LineModel HermitianMetric)
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}} {k : Type} [Field k] [NumberField k]
variable {π : X ⟶ Spec (.of k)} {M : X.Modules} {L : Line X}

/-- Realize the extension sheaf and the generic-fibre isomorphism of a model simultaneously. -/
@[expose] public noncomputable def Chart.rep {m : Model π M} {e : M ≅ sheaf L} (c : Chart m e) :
    LineModel π L := ⟨_, _, m.proper, _, m.genericFibre, c.extension, c.unit, c.regular⟩

/-- The framed Hermitian metric associated to the sheaf metric has exactly the supplied
scale, including at non-real embeddings. -/
@[expose] public noncomputable def metric (e : M ≅ sheaf L) (H : Hermitian π (coord e)) :
    HermitianMetric L where
  scale x := H.scale x.hom
  pos x := H.pos x.hom
  conj x := H.conj x.hom
  continuous := hermitian_raw_continuous e H

/-- Any chosen stalk bases for a line sheaf admit a Hermitian metric. -/
public theorem exists_metric [IsProper π] (h : IsLine M) (b : StalkCoordinates M) :
    Nonempty (Hermitian π b) := by
  obtain ⟨L, r⟩ := isLine_iff_exists_representation.mp h
  obtain ⟨L', e, rfl⟩ := r.present_coords b
  obtain ⟨H⟩ := HermitianMetric.exists_metric π L'
  exact ⟨hermitianOfScale π e H.scale H.pos H.conj (fun _ _ => H.continuous)⟩

/-- A framed model of the line induces a model of any isomorphic module sheaf, with
*identical* base and total space. Integral flatness, if present, is thus unchanged. -/
@[expose] public noncomputable def modelOfRep (m : LineModel π L) (e : M ≅ sheaf L) : Model π M :=
  { Y := m.Y, base := m.base, proper := m.proper, j := m.j, genericFibre := m.pb,
    ext := sheaf m.line, line := (represents_sheaf _).line,
    ident := (Geometry.Line.realize_pull m.line m.j).some ≪≫
      (Geometry.Bridge.from_unit _ _ m.iso m.regular).choose ≪≫ e.symm }

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

/-- A frame on the original valuation ring computes the order defined by the completed
valuation ring, with the same sign convention in both formulas. -/
public theorem Chart.ord_eq {m : Model π M} {e : M ≅ sheaf L} (c : Chart m e)
    (x : Pt π F) (w : FinPlace F) (a : F) (ha : a ≠ 0) :
    ord m (coord e) x w a = c.rep.ord ⟨x.val⟩ w a := by
  let y := c.rep.extPt ⟨x.val⟩ w
  have hy := congrArg pt.hom (c.rep.extPt_map ⟨x.val⟩ w)
  obtain ⟨u, hu⟩ := c.extension.exists_frame' y.support
  have v := c.rep.ord_any_frame ⟨x.val⟩ w ha (s := u.val) hu (Pi.isUnit_iff.mp u.isUnit _)
  rw [c.localOrder_uncompleted x w y.hom hy u hu a ha]
  change w.valuation F (a / c.frameValue x u) = WithZero.exp (-c.rep.ord ⟨x.val⟩ w a) at v
  rw [v, WithZero.log_exp, neg_neg]

/-- Equality of the entire height formula, without any bound or replacement of the height. -/
public theorem Chart.formula_eq_cvHeight {m : Model π M} {e : M ≅ sheaf L} (c : Chart m e)
    (H : Hermitian π (coord e)) (x : Pt π F) (a : F) (ha : a ≠ 0) :
    formula m (coord e) H x a = Geometry.cvHeight c.rep (metric e H) ⟨x.val⟩ a := by
  unfold formula Geometry.cvHeight
  simp_rw [fun w => c.ord_eq x w a ha]
  rfl

end AbcDConjecture.Vojta.Comparison
