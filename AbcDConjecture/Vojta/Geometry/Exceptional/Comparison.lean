/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Statements
public import AbcDConjecture.Vojta.Geometry.Birational.Resolution
public import AbcDConjecture.Vojta.Geometry.Exceptional.Framed.LogGeneralType
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
public import AbcDConjecture.Vojta.Geometry.Logarithmic.CanonicalBundle
import AbcDConjecture.Vojta.Comparison.LogCanonical
import AbcDConjecture.Vojta.Comparison.Volume
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionComparison
import AbcDConjecture.Vojta.Geometry.Birational.ResolutionTransport
import AbcDConjecture.Vojta.KrullDimension

/-!
# Comparing log general type and the exceptional set

The two definitions use different lines: the sheaf definition uses the chosen log canonical
bundle, while the framed definition uses the determinant line and the boundary line. On
each resolution these lines represent each other. Consequently the two tests for a bad
subvariety, and hence their unions and images from the algebraic closure, agree.
-/

open CategoryTheory _root_.AlgebraicGeometry

namespace AbcDConjecture.Vojta.Comparison

variable {X Y : Scheme.{0}} {k : Type} [Field k] [CharZero k]
variable {π : X ⟶ Spec (.of k)} {D : Set X} {f : Y ⟶ X}

/-- For an integral closed subscheme positive dimension is equivalent to having two
distinct points. -/
public lemma positiveDimensional_iff (i : Y ⟶ X) :
    IsPositiveDimensionalSubvariety i ↔ IsIntegral Y ∧ IsClosedImmersion i ∧ Nontrivial Y := by
  unfold IsPositiveDimensionalSubvariety
  exact and_congr_right fun _ => and_congr_right fun _ =>
    (nontrivial_iff_topologicalKrullDim_pos Y).symm

/-- On a given resolution the sheaf-theoretic bigness is precisely bigness of the framed
log canonical line. -/
public lemma res_big_iff (hD : IsClosed D) (hf : Geometry.Resolves π D f) :
    Big (f ≫ π) (logK π D f) ↔ Geometry.Big (Geometry.logCanonical (f ≫ π) (f ⁻¹' D)) := by
  have := hf.integral
  have := hf.proper_comp
  exact (represents_logK hD ((resolution_iff hD).mpr hf)).big_iff _

/-- Both definitions quantify over the same resolution and test the same bigness condition. -/
public lemma generalType_iff (π : X ⟶ Spec (.of k)) (hD : IsClosed D) :
    GeneralType π D ↔ Geometry.LogGeneral π D :=
  exists_congr fun _ => exists_congr fun _ => by
    rw [resolution_iff hD]
    exact and_congr_right (res_big_iff hD)

/-- The two definitions of a pair of geometric log general type agree after extending scalars
to the algebraic closure. -/
public lemma logGeneralTypePair_iff (π : X ⟶ Spec (.of k)) (hD : IsClosed D) :
    Pair π D ↔ Geometry.GeomLogGeneral π D :=
  generalType_iff _ (hD.preimage (Geometry.geomProj π).continuous)

/-- The bad union uses precisely the same positive-dimensional closed subvarieties in both
presentations. -/
public lemma exceptionalUnion_eq (π : X ⟶ Spec (.of k)) (hD : IsClosed D) :
    exceptionalUnion π D = Geometry.badUnion π D := by
  refine congrArg (D ∪ ·) (Set.ext fun x => ?_)
  simp only [Set.mem_ofPred_eq, positiveDimensional_iff]
  constructor
  · rintro ⟨Y, i, ⟨a, b, c⟩, ne, ng, hx⟩
    exact ⟨Y, a, c, i, b, ne, (generalType_iff _ (hD.preimage i.continuous)).not.mp ng, hx⟩
  · rintro ⟨Y, a, c, i, b, ne, ng, hx⟩
    exact ⟨Y, i, ⟨a, b, c⟩, ne, (generalType_iff _ (hD.preimage i.continuous)).not.mpr ng, hx⟩

/-- Taking images from the algebraic closure identifies the two descended exceptional sets. -/
public lemma exceptionalLocus_eq (π : X ⟶ Spec (.of k)) (hD : IsClosed D) :
    exceptionalLocus π D = Geometry.exceptional π D :=
  congrArg ((Geometry.geomProj π) '' ·)
    (exceptionalUnion_eq _ (hD.preimage (Geometry.geomProj π).continuous))

end AbcDConjecture.Vojta.Comparison
