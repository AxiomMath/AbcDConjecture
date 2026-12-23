/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Frob.Free
public import AbcDConjecture.Transcendence.Geo.Log.Family
public import AbcDConjecture.Transcendence.Geo.Log.FormsSh
public import AbcDConjecture.Transcendence.Geo.Log.SNCDivisors
public import AbcDConjecture.Transcendence.Geo.QC.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import AbcDConjecture.Transcendence.Deep.Frob.Scheme
import AbcDConjecture.Transcendence.Deep.Frob.LiftSquare
import AbcDConjecture.Transcendence.Geo.Log.DiffSh
import AbcDConjecture.Transcendence.Geo.Log.LogSch
import AbcDConjecture.Transcendence.Geo.Log.PrelogSh
import AbcDConjecture.Transcendence.Geo.Log.TopPrelog
import AbcDConjecture.Transcendence.Geo.QC.Finite
import AbcDConjecture.Transcendence.Geo.QC.Free
import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import AbcDConjecture.Transcendence.Geo.Smooth.Affine
import AbcDConjecture.Transcendence.Geo.Smooth.Criterion
import AbcDConjecture.Transcendence.Geo.Smooth.Defs
import AbcDConjecture.Transcendence.Geo.Smooth.SNCBasic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The log bundle for an SNC divisor

If the target prelog is trivial and there is a free chart in
coordinates on the source, the logarithmic differentials have
a basis made of dlog of those coordinates, supplemented by ordinary
dx on complementary coordinates.
-/

public section
noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Topology Filter

namespace AbcDConjecture.Transcendence

open AbcDConjecture Module LogSch
open AbcDConjecture.AlgebraicGeometry.Scheme (RegAt regAt_𝒪)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom
open Prelog

namespace LogFam

variable {T : LogSch} (A : LogFam T)
variable {ι κ : Type} [_root_.Finite ι] [_root_.Finite κ]
variable {x : A.X}
variable (ht : T.TrivialAt (A.π.hom x))
variable {z : ι → A.total.M x} {y : κ → A.X.presheaf.stalk x}
variable (hz : (A.log.stalk x).IsFreeChart z)
variable (c : A.π.hom.Chart x (Sum.elim (A.total.α x ∘ z) y))

/-- The basis of logarithmic forms from a free log chart and complementary coordinates. -/
def freeBasis : Basis (ι ⊕ κ) (A.X.presheaf.stalk x) (A.diff.stalk x).Omega :=
  (A.π.isCoord_free ht hz c).basis (hz.isCancel (A.total.isLog x))

lemma freeBasis_apply (j) :
    A.freeBasis ht hz c j =
      Sum.elim ((A.diff.stalk x).dlog ∘ z) ((A.diff.stalk x).dx ∘ y) j := by
  refine ((A.π.isCoord_free ht hz c).basis_apply (hz.isCancel (A.total.isLog x)) j).trans ?_
  cases j <;> rfl

end LogFam

namespace LogSch

variable {X T : Scheme.{0}} {ι : Type} {D : ι → X.IdealSheafData}
variable (f : ofDivisors D ⟶ units T)

local notation "A" => LogFam.mk (ofDivisors D) f

end LogSch
end AbcDConjecture.Transcendence
