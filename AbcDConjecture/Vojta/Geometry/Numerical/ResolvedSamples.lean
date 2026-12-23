/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Presentation
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Statements
import AbcDConjecture.Transcendence.Geo.Proj.Ample
import AbcDConjecture.Transcendence.Geo.Proj.Defs
import AbcDConjecture.Transcendence.Geo.Proj.LineScheme
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Numerical
import AbcDConjecture.Vojta.Comparison.Positivity
import AbcDConjecture.Vojta.Comparison.Projective
import AbcDConjecture.Vojta.Comparison.Representation
import AbcDConjecture.Vojta.Geometry.Birational.BigPullback
import AbcDConjecture.Vojta.Geometry.Birational.IsomorphismLocus
import AbcDConjecture.Vojta.Geometry.LineBundle.Big
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.KrullDimension

/-!
# The reference line on a resolved sample

The ample reference line restricts to an ample line on the embedded subvariety, and pulls back to a
big line on its resolution. Its sheaf class on the resolution agrees with the class of its framed
realization.
-/

open AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Vojta.Geometry.Numerical

open AbcDConjecture.AlgebraicGeometry Comparison Bridge
open AbcDConjecture.AlgebraicGeometry.Scheme (Line)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (lineMap)

variable {k : Type} [Field k] {X Y V : Scheme.{0}} {π : X ⟶ Spec (.of k)} {D : Set X}
    {H : X.Modules} {A : Line X} {i : Y ⟶ X} {f : V ⟶ Y}

/-- On a resolution used in the threshold, the reference class is big, the source is
nontrivial and the inverse exceptional locus is still proper. -/
public theorem resolved_test (hp : Projective π) (hi : Tested π D i)
    (hf : Resolution (i ≫ π) (i ⁻¹' D) f) (hA : Represents A H) (ha : Ample H) :
    Big (lineMap (f ≫ i) A) ∧ Nontrivial V ∧ (f ≫ i) ⁻¹' exceptionalUnion π D ≠ Set.univ := by
  have := hi.1.1
  have := hi.1.2.1
  have := hf.1
  have := (projective_iff π).mp hp
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := QuasiCompact.compactSpace_of_compactSpace i
  have := quasiSeparatedSpace_of_quasiSeparated (i ≫ π)
  have := (projective_iff _).mp hf.2.2.1
  have := IsProjective.isProper (f ≫ i ≫ π)
  have := IsProper.of_comp f (i ≫ π)
  have := hf.2.2.2.1.surjective
  have : Nontrivial Y := (subsingleton_or_nontrivial Y).resolve_left fun _ =>
    hi.1.2.2.not_ge (topologicalKrullDim_zero_of_discreteTopology _)
  refine ⟨?_, f.surjective.nontrivial, ?_⟩
  · rw [AlgebraicGeometry.Scheme.Hom.comp_lineMap]
    exact (((hA.ample_iff.mp ha).pull_affine i).big).pull_birat hf.2.2.2.1
  · exact fun h => hi.2 (f.surjective.preimage_injective (h.trans Set.preimage_univ.symm))

/-- The set of slopes of the actual module sheaves on a resolution is exactly the set of
slopes computed from the log canonical line and the pulled-back framed reference line. -/
public theorem resolved_slopes [PerfectField k] (hD : IsClosed D)
    (hf : Resolution (i ≫ π) (i ⁻¹' D) f) (hA : Represents A H) :
    slopes (logK (i ≫ π) (i ⁻¹' D) f) ((Scheme.Modules.pullback (f ≫ i)).obj H) =
      slopes (sheaf (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)))
        (sheaf (lineMap (f ≫ i) A)) :=
  slopes_congr (represents_logK (hD.preimage i.continuous) hf).some (hA.pull (f ≫ i)).some

end AbcDConjecture.Vojta.Geometry.Numerical
