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
public import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
public import AbcDConjecture.Vojta.Geometry.Birational.Morphism
public import AbcDConjecture.Vojta.Geometry.LineBundle.Big
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.QuasiSeparated
public import Mathlib.Topology.Sober
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Topology.Inseparable

/-!
# Big pullback along a birational morphism
-/

public section

open _root_.AlgebraicGeometry CategoryTheory AbcDConjecture

namespace AbcDConjecture.Vojta

open Geometry

/-- The isomorphism locus of a separated birational morphism from a reduced scheme contains
the generic point of the irreducible target. -/
lemma Birat.genericPoint_mem_isoLocus {X Y : Scheme} {f : Y ⟶ X}
    [IrreducibleSpace X] [AlgebraicGeometry.IsReduced Y] [IsSeparated f]
    (hf : Birat f) : genericPoint X ∈ isoLocus f := by
  obtain ⟨x, hx⟩ := hf.dense_isoLocus.nonempty
  exact (genericPoint_specializes x).mem_open (isoLocus f).isOpen hx

namespace Geometry

/-- Bigness is preserved by separated birational pullback from a reduced scheme. -/
lemma Big.pull_birat {X Y : Scheme.{0}} {f : Y ⟶ X} {L : X.Line}
    [IrreducibleSpace X] [AlgebraicGeometry.IsReduced Y] [IsSeparated f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (h : Big L) (hf : Birat f) : Big (f.lineMap L) :=
  have := hf.isDominant
  h.pull_isAffineHom f hf.genericPoint_mem_isoLocus

end Geometry

end AbcDConjecture.Vojta
