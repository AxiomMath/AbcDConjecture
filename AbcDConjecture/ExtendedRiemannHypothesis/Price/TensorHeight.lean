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
import AbcDConjecture.Transcendence.Arith.Geometry.Transference
import AbcDConjecture.Transcendence.Schanuel.TensorPrice.Square
import AbcDConjecture.Transcendence.Schanuel.TensorHeight.Existence
import AbcDConjecture.Transcendence.Schanuel.Cube.Amplification
import AbcDConjecture.Transcendence.Tensor.Diagonal.DiskPanel
import AbcDConjecture.Transcendence.Tensor.Diagonal.DiskRouting
import AbcDConjecture.Transcendence.Tensor.Diagonal.Final
import AbcDConjecture.Transcendence.Tensor.Diagonal.GrammarStep
import AbcDConjecture.Transcendence.Tensor.Diagonal.HostSimulate
import AbcDConjecture.Transcendence.Tensor.Diagonal.PatchFinish
import AbcDConjecture.Transcendence.Tensor.Diagonal.PhaseA
import AbcDConjecture.Transcendence.Tensor.Diagonal.PhaseBOutput
import AbcDConjecture.Transcendence.Tensor.Diagonal.SeparatorConstruction
import AbcDConjecture.Transcendence.Tensor.Diagonal.SeparatorMeso
import AbcDConjecture.Transcendence.Tensor.Diagonal.SeparatorNumeric
import AbcDConjecture.Transcendence.Tensor.Diagonal.SeparatorTree
import AbcDConjecture.Transcendence.Tensor.Robust.Final
import AbcDConjecture.Transcendence.Tensor.Tropical.Crossing
import AbcDConjecture.Transcendence.Tensor.WireGeometry.Crossing
import AbcDConjecture.Transcendence.Tensor.WireGeometry.Kirsz

/-!
# A tensor profile with a height obstruction

Combine the diagonal estimates with the geometric price bounds and
transference. Cube amplification then provides the height obstruction.
-/

namespace AbcDConjecture.ExtendedRiemannHypothesis.Price.Height

open AbcDConjecture.Transcendence Tensor Diagonal WireGeometry
open AbcDConjecture.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/-- A tight conic profile with a height obstruction on each number field containing `i`. -/
public theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep
    MetricResults.assemblyStep noCrossing
  have laws := @TensorPrice.of_estimates Arith.TransferLaws.assemblyStep
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates laws)

end AbcDConjecture.ExtendedRiemannHypothesis.Price.Height
