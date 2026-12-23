/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.JointRadical
import AbcDConjecture.Vojta.Unbounded.LinearForms.Bounds
import AbcDConjecture.Vojta.Unbounded.LinearForms.JointRadicalBound

/-! # The joint radical inequality on a product of three-marked lines -/

public section

namespace AbcDConjecture.Vojta.Unbounded.LinearForms

/-- Off one exceptional hypersurface the sum of the coordinate heights is bounded by the joint
radical for the markings `0`, `1`, `∞` and the field cost (as mentioned in Remark 10.1). -/
theorem jointRadicalBound : JointRadicalBound :=
  JointRadicalBound.of_forms uniformFormsBound

end AbcDConjecture.Vojta.Unbounded.LinearForms
