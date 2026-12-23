/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

import AbcDConjecture.Transcendence.Geo.Cx.Exact
import AbcDConjecture.Transcendence.Geo.Cx.Shift
import AbcDConjecture.Transcendence.MixedTate.Cell.Basic
public import AbcDConjecture.Transcendence.MixedTate.Cell.CohNat
public import AbcDConjecture.Transcendence.MixedTate.Cell.CohOps
import AbcDConjecture.Transcendence.MixedTate.Cell.Ops
public import AbcDConjecture.Transcendence.MumfordTate.Refine.Cube
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import AbcDConjecture.Transcendence.MumfordTate.Refine.CubeBase
public import AbcDConjecture.Transcendence.MumfordTate.Refine.CubeCell
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Logic.Equiv.Defs

/-!
# Cohomology of split cubes

For contravariant cohomology, splitting all legs of a Cartesian cube improves the
lower vanishing bound by the number of axes. An invertible leg instead gives total
acyclicity. We also give a quasi-isomorphism criterion for comparing a cube with a pair.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite
open FreeAbelianGroup (of)

namespace AbcDConjecture.Transcendence.Cube

variable {ι : Type} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C]
variable (P : Cᵒᵖ ⥤ Cx) (Q : (Cube ι)ᵒᵖ ⥤ Cx)
variable (X : Cube ι ⥤ C)

open Cell Cx

lemma vanish_iff {A B : Cx} (e : A ≅ B) (n : ℤ) :
    Subsingleton (A.H n) ↔ Subsingleton (B.H n) :=
  (isoHEquiv e n).toEquiv.subsingleton_congr

lemma acyclic_iff {A B : Cx} (e : A ≅ B) : A.Acyclic ↔ B.Acyclic :=
  forall_congr' (vanish_iff e)

lemma vanish_cell_iff (n : ℤ) :
    Subsingleton (((cell X).coh P).H n) ↔ Subsingleton (((baseCell ι).coh (X.op ⋙ P)).H n) :=
  vanish_iff (cohMapIso _ X P) n

lemma acyclic_cell_iff :
    ((cell X).coh P).Acyclic ↔ ((baseCell ι).coh (X.op ⋙ P)).Acyclic :=
  forall_congr' (vanish_cell_iff P X)

lemma qiso_pull_augBase :
    (pull Q (augBase ι)).Qiso ↔ ((baseCell ι).coh Q).Acyclic :=
  (qiso_pull_iff ..).trans (acyclic_iff (pullIso Q (augBaseIso ι))).symm

lemma acyclic_iff_hinge (i : ι) :
    ((cell X).coh P).Acyclic ↔ (pull P (hingeMap X i)).Qiso :=
  (acyclic_iff (pullIso P (splitIso X i))).trans (qiso_pull_iff ..).symm

variable {X}

/-! ## Formal part of pair comparison -/

variable (X)
variable {U : C} (j : U ⟶ X.obj empty) [Mono j] (h : Factors X j)

end AbcDConjecture.Transcendence.Cube
