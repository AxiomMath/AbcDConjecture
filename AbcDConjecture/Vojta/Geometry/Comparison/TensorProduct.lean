/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Comparison.LineBundles
import AbcDConjecture.Vojta.Geometry.LineBundle.InvertibleSheaves
import AbcDConjecture.Transcendence.Geo.Proj.Twist
import AbcDConjecture.Transcendence.RingSh.SchemeModules

/-!
# Framed lines and isomorphisms of their sheaves

A unit section of the quotient of two framed lines gives a sheaf isomorphism with the prescribed
stalk maps; conversely every isomorphism comes from such a unit.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw modFunctor modEquivalence modStalk_map)
open scoped RingSh.Realization

namespace AbcDConjecture.Vojta.Geometry.Bridge

variable {X : Scheme.{0}}

/-- A unit frame for the quotient of two lines gives a sheaf isomorphism multiplying by that
unit at every stalk. -/
theorem from_unit (L K : Line X) (u : (Raw X)ˣ) (hu : (K / L).Reg u.val) :
    ∃ e : sheaf L ≅ sheaf K, MulBy e u := by
  have h' := LineBundle.principal_mul_eq_iff.mpr hu
  let g := LineBundle.equivOfPrincipal (L := L) (K := K) u h'
  refine ⟨(modFunctor X).mapIso g.toIso, fun x a => ?_⟩
  exact (modStalk_map X g.toHom x a).trans
    (LineBundle.equivOfPrincipal_apply (L := L) (K := K) u h' _ _)

/-- A sheaf isomorphism is given stalkwise by multiplication by a unit frame for the quotient. -/
theorem to_unit (L K : Line X) (e : sheaf L ≅ sheaf K) :
    ∃ u : (Raw X)ˣ, (K / L).Reg u.val ∧ MulBy e u := by
  let i : L.toMod ≅ K.toMod := (modEquivalence X).fullyFaithfulFunctor.preimageIso e
  have eq : (modFunctor X).mapIso i = e := by ext : 1; simp [i]
  rw [← eq]
  obtain ⟨u, h, E⟩ := LineBundle.exists_unit_of_equiv (L := L) (K := K)
    (ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom))
  exact ⟨u, LineBundle.principal_mul_eq_iff.mp h,
    fun x a => (modStalk_map X i.hom x a).trans (E x _)⟩

end AbcDConjecture.Vojta.Geometry.Bridge

