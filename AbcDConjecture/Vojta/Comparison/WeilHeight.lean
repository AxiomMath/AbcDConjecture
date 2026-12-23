/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Vojta.Comparison.SheafIsomorphism
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Basic.Complex.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.ContinuousOn

/-! # Invariance of Weil heights under a sheaf isomorphism

Transport a model's generic-fibre identification and use the same coordinates and metric scale
under that identification. This leaves the defining height formula unchanged.
-/

open AlgebraicGeometry CategoryTheory

