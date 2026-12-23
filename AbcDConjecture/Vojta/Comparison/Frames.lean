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
import AbcDConjecture.Transcendence.Geo.Proj.Twist
import AbcDConjecture.Vojta.Geometry.Comparison.TensorProduct

/-! # Changing the stalk bases in a presentation

The choice of stalk coordinates in an arithmetic model need not agree with those of the first
framed presentation. Their transition is a family of units, not necessarily a regular unit
of the structure sheaf. Multiplying the framed line by the principal line of this family makes
the prescribed coordinates the coordinates of the new presentation.
-/

open AlgebraicGeometry CategoryTheory
open AbcDConjecture.Transcendence
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw 𝒪)

namespace AbcDConjecture.Vojta.Comparison

variable {X : Scheme.{0}} {M : X.Modules} {L K : Line X}

open Geometry.Bridge (sheaf trivialization eval MulBy)

/-- The comparison specification `MulBy` reads on sections as pointwise multiplication by
the same unit in the stalk frames. -/
public lemma eval_mul (t : sheaf L ≅ sheaf K) (u : (Raw X)ˣ) (h : MulBy t u)
    {U : X.Opens} (s : Γ(sheaf L, U)) (x : X) (hx : x ∈ U) :
    eval K (t.hom.app U s) x hx = u.val x * eval L s x hx := by
  refine Eq.trans ?_ (h x ((sheaf L).presheaf.germ U x hx s))
  exact congrArg (trivialization K x)
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx t.hom.mapPresheaf s).symm

/-- Every prescribed family of stalk bases is realized by a presentation of the same line
sheaf: the transition functions at the points can be arbitrary units. -/
public theorem Represents.present_coords (r : Represents L M) (b : StalkCoordinates M) :
    ∃ (L' : Line X) (e : M ≅ sheaf L'), coord e = b := by
  classical
  obtain ⟨i⟩ := r
  let t (x : X) := (coord i x).symm.trans (b x)
  have ht (x : X) (a : X.presheaf.stalk x) : t x a = a * t x 1 := by
    simpa only [smul_eq_mul, mul_one] using (t x).map_smul a 1
  have hu : IsUnit (fun x : X => t x 1 : Raw X) := by
    apply Pi.isUnit_iff.mpr
    intro x
    exact isUnit_iff_exists_inv.mpr ⟨(t x).symm 1,
      (mul_comm _ _).trans ((ht _ _).symm.trans ((t x).apply_symm_apply _))⟩
  let u := hu.unit
  let L' := LineBundle.principal (𝒪 X) u * L
  obtain ⟨e, he⟩ := Geometry.Bridge.from_unit L L' u (LineBundle.principal_mul_eq_iff.mp rfl)
  refine ⟨L', i ≪≫ e, funext fun x => ?_⟩
  ext a
  obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq a
  have hw (z) : b x z = u.val x * coord i x z := by
    calc
      b x z = t x (coord i x z) := by simp [t]
      _ = coord i x z * t x 1 := ht ..
      _ = _ := by rw [mul_comm]; rfl
  change coord (i ≪≫ e) x (M.presheaf.germ U x hx s) = _
  rw [hw, coord_eq, coord_eq]
  exact eval_mul e u he _ x hx

end AbcDConjecture.Vojta.Comparison
