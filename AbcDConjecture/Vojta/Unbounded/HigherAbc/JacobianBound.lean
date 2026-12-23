/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Unbounded.HigherAbc.HeightInequality
public import AbcDConjecture.Vojta.Unbounded.Transfer.JacobianInequalities
import AbcDConjecture.Vojta.Unbounded.HigherAbc.ExceptionalEquation
import AbcDConjecture.Vojta.Unbounded.HigherAbc.GenericBound
import AbcDConjecture.Vojta.Unbounded.HigherAbc.GenericFunctionField
import AbcDConjecture.Vojta.Unbounded.HigherAbc.HyperplaneJacobian
import AbcDConjecture.Vojta.Unbounded.HigherAbc.LocalHeight
import AbcDConjecture.Vojta.Unbounded.HigherAbc.Normalization

/-!
# Theorem B from the relative Jacobian inequality

The Jacobian estimate controls generic sequences. Normalization and extraction
give a single rational equation outside which the estimate is uniform.
-/

namespace AbcDConjecture.Vojta.Unbounded.HigherAbc

private theorem generic (jt : RelativeJacobianBound) : GenericBound := by
  intro m ι u F E _ _ _ _ _ a H hdeg hsum hne h1 hlim hcheap hdense δ hδ
  obtain ⟨K, _, _, _, x, φ, htb, hxne, hxsum, hx, hht⟩ :=
    exists_function_field u a hsum hne h1 hlim hdense
  have bound := score_bound jt hdeg hlim hcheap htb hxsum hxne φ (fun i => a i ∘ Fin.succ) hx hht hδ
  filter_upwards [bound] with i hb
  obtain ⟨sel, h⟩ := height_score (hsum i) (hne i) (h1 i)
  rw [← sub_le_iff_le_add, add_assoc, ← sub_le_iff_le_add']
  exact h.trans (hb sel)

/-- The relative Jacobian inequality implies Theorem B. -/
public theorem of_relativeJacobian (jt : RelativeJacobianBound) : SharpHigherAbc :=
  reduction (extract (generic jt))

end AbcDConjecture.Vojta.Unbounded.HigherAbc
