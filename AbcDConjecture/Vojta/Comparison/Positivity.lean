/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Comparison.Representation
public import AbcDConjecture.Transcendence.Geo.Proj.Ample
public import AbcDConjecture.Vojta.Geometry.LineBundle.Positivity
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import AbcDConjecture.Transcendence.Geo.Ideal.Line
import AbcDConjecture.Vojta.Comparison.CartierLine
import AbcDConjecture.Vojta.Geometry.LineBundle.SectionOperations

/-! # Positivity and generation in a framed presentation

The nonvanishing open of a regular framed section is the generation locus of its lift. This
identifies the two ampleness tests without imposing projectivity or integrality, and also
identifies effective framed lines with sheaves having a section that generates somewhere.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw unitOpen)

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {L : Line X} {M : X.Modules}

/-- On a quasi-compact scheme, ampleness of a line sheaf is equivalent to ampleness of
its framed presentation. -/
public theorem Represents.ample_iff (h : Represents L M) [CompactSpace X] :
    Ample M ↔ L.IsAmple := by
  constructor
  · intro a
    refine ⟨inferInstance, fun x => ?_⟩
    obtain ⟨n, hn, s, U, hx, hU⟩ := a x
    obtain ⟨e⟩ := h.pow n
    have r := raw_reg e s
    have hu y := (hU y).trans (raw_generates e s y trivial)
    refine ⟨n, hn, raw e s, r, (hu x).mp hx, ?_⟩
    have eq : unitOpen X (raw e s) = U.1 :=
      TopologicalSpace.Opens.ext (Set.ext fun y => r.mem_unitOpen.trans (hu y).symm)
    rw [eq]
    exact U.2
  · intro a x
    obtain ⟨n, hn, r, hr, hx, ha⟩ := a.exists_affine x
    obtain ⟨e⟩ := h.pow n
    obtain ⟨s, rfl⟩ := lift_global e hr
    exact ⟨n, hn, s, ⟨_, ha⟩, hr.mem_unitOpen.mpr hx, fun y =>
      hr.mem_unitOpen.trans (raw_generates e s y trivial).symm⟩

/-- On an integral scheme the effective classes used to define the numerical cone are
exactly the classes of effective framed lines: a generically nonzero section has
non-zero-divisor coordinates everywhere. -/
public theorem Represents.eff_iff_cartier [IsIntegral X] (h : Represents L M) :
    Geometry.Eff L ↔ ∃ D, IsEffectiveCartier D ∧ LineOf D M := by
  obtain ⟨e⟩ := h
  constructor
  · rintro ⟨r, hr, x₀, hu⟩
    obtain ⟨s, rfl⟩ := lift_global e hr
    obtain ⟨D, hD⟩ := AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData.exists_ideal_line hr
    have hM : LineOf D M := by
      refine ⟨(show Represents L M from ⟨e⟩).line, s, fun x => ⟨coord e x, ?_⟩⟩
      dsimp only
      rw [raw_coord e s x trivial]
      refine ⟨hD x, mem_nonZeroDivisors_iff_ne_zero.mpr (fun hz => ?_)⟩
      have ht := (hr x).toFn
      rw [hz, map_zero] at ht
      exact (mul_ne_zero (L.coeff_ne_zero x) ((hr x₀).atGen_ne_zero hu)) ht.symm
    exact ⟨D, effectiveCartier_of_lineOf hM, hM⟩
  · rintro ⟨D, _, hM⟩
    obtain ⟨_, s, hs⟩ := hM
    let x := genericPoint X
    obtain ⟨b, _, hb⟩ := hs x
    have hn := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hne : M.presheaf.germ ⊤ x trivial s ≠ 0 := by
      intro hz
      exact hn (hz ▸ b.map_zero)
    refine ⟨raw e s, raw_reg e s, x, ?_⟩
    rw [← raw_coord e s x trivial]
    change IsUnit (M := X.functionField) (coord e x (M.presheaf.germ ⊤ x trivial s))
    exact isUnit_iff_ne_zero.mpr (fun hz => hne ((coord e x).injective
      (hz.trans (coord e x).map_zero.symm)))

end AbcDConjecture.Vojta.Comparison
