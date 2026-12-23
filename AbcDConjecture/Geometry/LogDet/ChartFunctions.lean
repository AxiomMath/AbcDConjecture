/-
Copyright (c) 2026 AbcDConjecture contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbcDConjecture contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Geometry.LogDet.SchemeData
public import AbcDConjecture.Transcendence.Geo.Scheme.Stalk
import Mathlib.Topology.Neighborhoods

/-!
# Boundary units and representatives by raw functions

The local monomial theorem for a logarithmic chart is stated for a raw function regular at
a point and invertible off the boundary near that point. This is exactly the germ condition
`unitOff`, independent of the choice of representative.
-/

public section

open _root_.AlgebraicGeometry AbcDConjecture CategoryTheory Filter Topology

namespace AbcDConjecture.LogDet

variable {V : Scheme.{0}} (Δ : V.IdealSheafData) {p : V}

/-- A germ is a unit off the boundary exactly when it has such a raw representative. -/
theorem unitOff_iff_exists_raw (z : V.presheaf.stalk p) :
    unitOff Δ p z ↔ ∃ s : V.Raw, V.RegAt p s ∧ s p = z ∧
      ∀ᶠ y in 𝓝 p, y ∉ Δ.support → IsUnit (s y) := by
  constructor
  · rintro ⟨U, hp, f, hf, hu⟩
    refine ⟨_, V.regOn_rawOf U f p hp, (V.rawOf_apply f hp).trans hf, ?_⟩
    filter_upwards [U.isOpen.mem_nhds hp] with y hy hD
    rw [V.rawOf_apply f hy]
    exact hu y hy hD
  · rintro ⟨s, hs, rfl, hu⟩
    obtain ⟨U, hp, hU, f, h⟩ := hs.exists_mem hu
    refine ⟨U, hp, f, (h p hp).symm, fun y hy hD ↦ ?_⟩
    rw [← h y hy]
    exact hU y hy hD

end AbcDConjecture.LogDet
