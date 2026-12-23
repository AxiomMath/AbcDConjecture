/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.Relation
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Rows of differentiated constant relations and their minors -/

@[expose] public section

namespace AbcDConjecture.LogDet

variable {k K H J : Type*} [Field k] [Field K] [Algebra k K]

/-- Apply a word in the derivations to each coordinate and weight by a constant relation. -/
def row (D : H → Derivation k K K) (x : J → K) (c : J → k)
    (w : List H) : J → K := fun i ↦ c i • w.foldr (fun h y ↦ D h y) (x i)

/-- Span of the differentiated relation rows of order at most `l`. -/
def filtration [Fintype J] (D : H → Derivation k K K)
    (x : J → K) (l : ℕ) : Submodule K (J → K) :=
  Submodule.span K {v | ∃ c ∈ relations k x, ∃ w : List H, w.length ≤ l ∧ row D x c w = v}

/-- Signed maximal minor obtained by omitting the column `i`. -/
noncomputable def minor {n : ℕ} (D : H → Derivation k K K)
    (x : Fin (n + 1) → K) (c : Fin n → Fin (n + 1) → k) (w : Fin n → List H)
    (i : Fin (n + 1)) : K :=
  (-1) ^ i.val * (Matrix.of fun a j ↦ row D x (c a) (w a) (i.succAbove j)).det

end AbcDConjecture.LogDet
