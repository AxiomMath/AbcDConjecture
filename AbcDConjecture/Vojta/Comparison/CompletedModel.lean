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
import AbcDConjecture.Vojta.Geometry.Counting.ContactIndicator
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.Valued.ValuationTopology

/-! # Reduction over completed valuation rings

For an arithmetic model over the ring of integers, the base coordinates of the completed point
are integral at every finite place. Properness therefore gives a unique extension to the
completed valuation ring. The finite-place order changes by the additive valuation of a scalar
when the fibre vector is multiplied by that scalar.
-/

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField

namespace AbcDConjecture.Vojta.Comparison

variable {k F : Type} [Field k] [Field F] [NumberField F] [Algebra k F]
  {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} {L : X.Modules}

/-- A point on the generic fibre of a proper arithmetic model extends uniquely over the
completed valuation ring at every finite place. -/
public theorem extendsOne (m : Model π L) (x : Pt π F) (w : HeightOneSpectrum (𝓞 F)) :
    ∃! y, Extends m x w y := by
  let := m.proper
  refine Geometry.extends_affine (w.adicCompletionIntegers F) m.base
    (Spec.algebraMap F (w.adicCompletion F) ≫ x.val ≫ m.j) ?_
  have hbase : (Spec.algebraMap F (w.adicCompletion F) ≫ x.val ≫ m.j) ≫ m.base =
      Spec.algebraMap F (w.adicCompletion F) ≫ Spec.algebraMap k F ≫ Spec.algebraMap (𝓞 k) k := by
    rw [Category.assoc, Category.assoc, m.genericFibre.w, ← Category.assoc x.val, x.property]
  intro a
  rw [hbase, ← Spec.map_comp, ← Spec.map_comp, Spec.preimage_map]
  change algebraMap F (w.adicCompletion F) (algebraMap k F (a : k)) ∈ w.adicCompletionIntegers F
  let b := RingOfIntegers.mapRingHom (algebraMap k F) a
  rw [← RingOfIntegers.mapRingHom_apply (algebraMap k F) a]
  change Valued.v (algebraMap F (w.adicCompletion F) (b : F)) ≤ 1
  exact (w.valuedAdicCompletion_eq_valuation' (b : F)).trans_le (w.valuation_le_one b)

end AbcDConjecture.Vojta.Comparison

