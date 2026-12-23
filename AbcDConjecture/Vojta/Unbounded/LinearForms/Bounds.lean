/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.Degree
public import AbcDConjecture.Vojta.Unbounded.LinearForms.UniformBound
import AbcDConjecture.Vojta.Unbounded.LinearForms.FiniteObstruction.Nonexistence
import AbcDConjecture.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial
import AbcDConjecture.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound
import AbcDConjecture.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction

/-! # The uniform linear-forms estimate -/

namespace AbcDConjecture.Vojta.Unbounded.LinearForms

/-- Input A (§10): the linear-forms estimate with explicit exceptional degree for bases
in any number field. -/
public theorem uniformFormsBound :
    UniformFormsBound JetCount.exceptionalDegree :=
  uniformFormsBound_of_listObstruction JetCount.wittPolynomialBound
    ProbePlan.savingsBound FiniteObstruction.listObstruction

end AbcDConjecture.Vojta.Unbounded.LinearForms
