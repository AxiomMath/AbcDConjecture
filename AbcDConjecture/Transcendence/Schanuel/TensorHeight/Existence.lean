/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Schanuel.TensorHeight.Obstruction
public import AbcDConjecture.Transcendence.Schanuel.Cube.Basic
import AbcDConjecture.Transcendence.Schanuel.TensorHeight.Plane
import AbcDConjecture.Transcendence.Schanuel.TensorHeight.Amplification

/-!
# Existence of a profile with a height obstruction

Every number field in `ℂ` containing `i` admits a tight conic profile satisfying the height
condition.
-/

@[expose] public noncomputable section

namespace AbcDConjecture.Transcendence.Schanuel.TensorHeight

theorem HeightObstruction.of_estimates :
    TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube K _ _
  obtain ⟨H, metric, square, v, tight, conic, eq⟩ := cube K K.subtype
  exact ⟨v, tight, conic, height_of_fence K H v eq (fence_plane H
    (fun f => fence_square H metric square f))⟩

end AbcDConjecture.Transcendence.Schanuel.TensorHeight
