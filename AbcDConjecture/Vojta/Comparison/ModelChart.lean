/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.Stalk
import AbcDConjecture.Vojta.Comparison.Frames
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Comparison.TensorProduct
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Framed charts of arithmetic models

The generic-fibre identification acts on stalk coordinates by multiplication by a unit of the
quotient line. The extension's stalk coordinates can be prescribed independently of those on
the generic fibre.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw pt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap rawMap rawMap_apply)

namespace AbcDConjecture.Vojta.Comparison

open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
  {L : Line X} {M : X.Modules}

/-- A presentation of the extension and the unit giving the generic-fibre identification. -/
public structure Chart (m : Model π M) (e : M ≅ sheaf L) where
  /-- The framed line on the arithmetic model. -/
  extension : Line m.Y
  /-- A presentation of the extension sheaf by this line. -/
  present : m.ext ≅ sheaf extension
  /-- The multiplier of the generic-fibre identification in the two presentations. -/
  unit : (Raw X)ˣ
  /-- The multiplier is regular as a section of the quotient line. -/
  regular : (L / lineMap m.j extension).Reg unit.val
  /-- Restricting a model section multiplies the pulled-back coordinates by the chart unit. -/
  restrict {U : m.Y.Opens} (s : Γ(m.ext, U)) (x : X) (hx : m.j x ∈ U) :
    raw e (restrictSection m s) x = unit.val x * rawMap m.j (raw present s) x

/-- A model chart can realize any prescribed stalk bases on the extension. -/
public lemma chart_coord (m : Model π M) (e : M ≅ sheaf L) (b : StalkCoordinates m.ext) :
    ∃ c : Chart m e, coord c.present = b := by
  obtain ⟨N₀, hN₀⟩ := isLine_iff_exists_representation.mp m.line
  obtain ⟨N, d, hd⟩ := hN₀.present_coords b
  obtain ⟨p, hp⟩ := Geometry.Line.realize_pull_eval N m.j
  let A := Scheme.Modules.pullbackPushforwardAdjunction m.j
  let i := (Scheme.Modules.pullback m.j).mapIso d ≪≫ p
  let t := i.symm ≪≫ m.ident ≪≫ e
  obtain ⟨u, hu, ht⟩ := Geometry.Bridge.to_unit _ _ t
  refine ⟨⟨N, d, u, hu, ?_⟩, hd⟩
  intro U s x hx
  let s' : Γ(sheaf (lineMap m.j N), m.j ⁻¹ᵁ U) :=
    (A.homEquiv _ _ p.hom).app U (d.hom.app U s)
  have hs : e.hom.app _ (restrictSection m s) = t.hom.app _ s' := by
    have h : m.ident.hom ≫ e.hom =
        (Scheme.Modules.pullback m.j).map d.hom ≫ p.hom ≫ t.hom := by
      rw [← Category.assoc]
      exact (i.hom_inv_id_assoc (m.ident.hom ≫ e.hom)).symm
    have h' := congrArg (A.homEquiv _ _) h
    rw [A.homEquiv_naturality_right, A.homEquiv_naturality_left, A.homEquiv_naturality_right] at h'
    exact congrArg (fun f => f.app U s) h'
  have hx' : x ∈ m.j ⁻¹ᵁ U := hx
  rw [raw_eval _ _ x hx', hs, eval_mul t u ht s' x hx', rawMap_apply, raw_eval d _ _ hx]
  exact congrArg (u.val x * ·) (hp U _ _ hx)

/-- Every model of a presented line admits a chart. -/
public lemma chart (m : Model π M) (e : M ≅ sheaf L) : Nonempty (Chart m e) := by
  obtain ⟨N, ⟨d⟩⟩ := isLine_iff_exists_representation.mp m.line
  obtain ⟨c, _⟩ := chart_coord m e (coord (L := N) d)
  exact ⟨c⟩

section Evaluation

variable {R : Type} [CommRing R] [IsLocalRing R]

/-- `pt.eval` for a local-ring-valued point given as a scheme morphism. -/
public noncomputable abbrev evalRaw (x : Spec (.of R) ⟶ X) : Raw X →+* R :=
  pt.eval ⟨x⟩

/-- A sheaf section and its raw coordinates have the same value at a local-ring-valued point. -/
public lemma value_eq_evalRaw (e : M ≅ sheaf L) (x : Spec (.of R) ⟶ X) {U : X.Opens}
    (s : Γ(M, U)) (hx : x (IsLocalRing.closedPoint R) ∈ U) :
    value (coord e) s x hx = evalRaw x (raw e s) :=
  congrArg (Scheme.stalkClosedPointTo x) (raw_coord e s _ hx)

variable {m : Model π M} {e : M ≅ sheaf L}

/-- A model section's restricted value is the chart unit times its raw value on the model. -/
public lemma Chart.value (c : Chart m e) (x : Spec (.of R) ⟶ X) {U : m.Y.Opens}
    (s : Γ(m.ext, U)) (hx : m.j (x (IsLocalRing.closedPoint R)) ∈ U) :
    Vojta.value (coord e) (restrictSection m s) x hx =
      evalRaw x c.unit.val * evalRaw (x ≫ m.j) (raw c.present s) := by
  have hx' : x (IsLocalRing.closedPoint R) ∈ m.j ⁻¹ᵁ U := hx
  change Vojta.value (coord e) (restrictSection m s) x hx' = _
  let p : pt X R := ⟨x⟩
  rw [value_eq_evalRaw]
  change p.eval _ = p.eval _ * (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt m.j p).eval _
  rw [pt.eval_pt, ← map_mul]
  exact p.eval_congr (c.restrict s _ hx)

end Evaluation

end AbcDConjecture.Vojta.Comparison
