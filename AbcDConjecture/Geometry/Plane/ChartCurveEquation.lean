/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Basic
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.FunctionField
public import AbcDConjecture.Vojta.Unbounded.Four.Plane.PlaneCurve
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Nullstellensatz
import AbcDConjecture.Vojta.Unbounded.Four.Plane.CoordinateRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Equations of closed curves in the four-term chart -/

namespace AbcDConjecture.Plane

open MvPolynomial Transcendence Vojta.Unbounded.Four

/-- Chart-equation helper for Lemma 6.1.
A height-one prime of the affine plane meeting the boundary complement has a unique
normalized irreducible equation, cutting out precisely the same points on the complement. -/
public theorem existsUnique_chartCurve_of_height_one
    (P : Ideal Poly) [P.IsPrime] (hP : P.height = 1)
    (hmeets : ({x | U x} ∩ zeroLocus qbar P).Nonempty) :
    ∃! s : Curve, s.ideal = P ∧ locus s.poly = {x | U x} ∩ zeroLocus qbar P := by
  have hprincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hP
  obtain ⟨f, hf⟩ := hprincipal.principal
  change P = Ideal.span {f} at hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact P.ne_bot_of_height_eq_one hP (by simpa using hf)
  have hprime : Prime f := (Ideal.span_singleton_prime hf0).mp (hf ▸ ‹P.IsPrime›)
  have hpoints (g : Poly) : locus g = {x | U x} ∩ zeroLocus qbar (Ideal.span {g}) := by
    ext x
    simp [locus, zeroLocus_span, MvPolynomial.aeval_eq_eval]
  obtain ⟨s, hs⟩ := exists_curve hprime.irreducible (by rwa [hpoints, ← hf])
  have hI : s.ideal = P := (Ideal.span_singleton_eq_span_singleton.mpr hs.symm).trans hf.symm
  refine ⟨s, ⟨hI, by rw [← hI]; exact hpoints s.poly⟩, ?_⟩
  intro t ht
  exact Curve.eq_of_associated (Ideal.span_singleton_eq_span_singleton.mp (ht.1.trans hI.symm))

end AbcDConjecture.Plane
