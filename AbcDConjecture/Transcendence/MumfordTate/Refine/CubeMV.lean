/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Basic
public import AbcDConjecture.Transcendence.Geo.Cx.Cart
public import AbcDConjecture.Transcendence.MixedTate.Cell.Basic
public import AbcDConjecture.Transcendence.MumfordTate.Refine.Cube
public import AbcDConjecture.Transcendence.MumfordTate.Refine.CubeBase
public import AbcDConjecture.Transcendence.MumfordTate.Refine.CubeCoh
import AbcDConjecture.Transcendence.Geo.Cx.Actions
import AbcDConjecture.Transcendence.Geo.Cx.Shift
import AbcDConjecture.Transcendence.MixedTate.Cell.CohNat
import AbcDConjecture.Transcendence.MixedTate.Cell.Devissage
import AbcDConjecture.Transcendence.MixedTate.Cell.Vanish
import Mathlib.CategoryTheory.Opposites
import Mathlib.CategoryTheory.Whiskering

/-!
# Acyclicity of cubes

Criteria for contravariant diagrams on the cube index category.
-/

@[expose] public section
open CategoryTheory Opposite
namespace AbcDConjecture.Transcendence.Cube
open Cx Cell

universe u
variable {ι : Type} [LinearOrder ι] [Fintype ι]

variable {P Q R S : (Cube ι)ᵒᵖ ⥤ Cx.{u}}

/-- Vertexwise homotopy cartesian squares give a Mayer–Vietoris vanishing criterion
for total cubical cohomology. -/
lemma vanish_mv (t : P ⟶ Q) (l : P ⟶ R) (r : Q ⟶ S) (b : R ⟶ S)
    (sq : ∀ a, IsCart (t.app a) (l.app a) (r.app a) (b.app a))
    {n : ℤ}
    (hq : Subsingleton (((baseCell ι).coh Q).H n))
    (hr : Subsingleton (((baseCell ι).coh R).H n))
    (hs : Subsingleton (((baseCell ι).coh S).H (n - 1))) :
    Subsingleton (((baseCell ι).coh P).H n) :=
  ⟨fun _ _ ↦ ((baseCell ι).isCart_cohNat_global
      (f := .ofNatTrans t) (a := .ofNatTrans l)
      (b := .ofNatTrans r) (g := .ofNatTrans b) sq).joint_inj
    (sub_add_cancel n 1) hs (hq.elim ..) (hr.elim ..)⟩

/-- In a vertexwise homotopy cartesian square, acyclicity of the other three total
complexes implies acyclicity of the upper-left total complex. -/
lemma acyclic_mv (t : P ⟶ Q) (l : P ⟶ R) (r : Q ⟶ S) (b : R ⟶ S)
    (sq : ∀ a, IsCart (t.app a) (l.app a) (r.app a) (b.app a))
    (hq : ((baseCell ι).coh Q).Acyclic)
    (hr : ((baseCell ι).coh R).Acyclic)
    (hs : ((baseCell ι).coh S).Acyclic) :
    ((baseCell ι).coh P).Acyclic :=
  fun _ ↦ vanish_mv t l r b sq (hq _) (hr _) (hs _)

/-- A cube of acyclic complexes has acyclic total complex. -/
lemma acyclic_terms (P : (Cube ι)ᵒᵖ ⥤ Cx.{u})
    (h : ∀ a, (P.obj a).Acyclic) : ((baseCell ι).coh P).Acyclic :=
  fun _ ↦ (baseCell ι).vanish fun _ ↦ h _ _

/-- An axis with edge maps quasi-isomorphisms implies total acyclicity. -/
lemma acyclic_axis (P : (Cube ι)ᵒᵖ ⥤ Cx.{u}) (i : ι)
    (h : ∀ a, (P.map ((hinge i).app a).op).Qiso) :
    ((baseCell ι).coh P).Acyclic := by
  refine (acyclic_cell_iff P (𝟭 _)).mp ((acyclic_iff_hinge P (𝟭 _) i).mpr ?_)
  let A := baseCell (Rest i)
  refine (qiso_iff_square ?_ (iso_qiso (A.cohMapIso (lower i) P))
    (iso_qiso (A.cohMapIso (upper i) P))).mpr
    (A.qiso_cohTrans (f := Functor.whiskerRight (NatTrans.op (hinge i)) P) (fun _ ↦ h _))
  exact (A.cohMapIso_trans P (hinge i)).symm

end AbcDConjecture.Transcendence.Cube
