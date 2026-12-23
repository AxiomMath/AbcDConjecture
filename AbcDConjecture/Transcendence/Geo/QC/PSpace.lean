/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Proj.Defs
public import AbcDConjecture.Transcendence.Geo.Proj.Line
public import AbcDConjecture.Transcendence.Geo.Proj.Polynomial
public import AbcDConjecture.Transcendence.Geo.Proj.Tautological
public import AbcDConjecture.Transcendence.Geo.QC.Cohom
public import AbcDConjecture.Transcendence.Geo.QC.LineDuality
public import AbcDConjecture.Transcendence.Geo.QC.Scalar
public import AbcDConjecture.Transcendence.Geo.Scheme.Sheaf
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Cohomology of twists on projective space
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory Limits Function
open AbcDConjecture.AlgebraicGeometry AbcDConjecture.AlgebraicGeometry.PSpace

namespace QC

variable (A ι : Type) [CommRing A]

abbrev twistLine := relO1 (Sp A) ι
abbrev twistModule (d : ℤ) := (twistLine A ι).powMod d
abbrev planeSections : A →+*
    (AbcDConjecture.AlgebraicGeometry.Scheme.𝒪 (Sp A ⨯ PSpace ι)).Sections :=
  (prod.fst : Sp A ⨯ PSpace ι ⟶ Sp A).spSections

/-- The scalar action on twist sections (via global functions). -/
abbrev twistSectionsScalar (d : ℤ) :=
  Module.compHom (twistModule A ι d).Sections (planeSections A ι)

/-- Evaluating a homogeneous polynomial as a section of the twist. -/
def twistPoly (d : ℕ) :
    letI := twistSectionsScalar A ι d
    MvPolynomial.homogeneousSubmodule ι A d →ₗ[A]
      (twistModule A ι d).Sections :=
  letI := twistSectionsScalar A ι d
  { toFun p := LineBundle.sectionOfReg _ (poly p.1) (by
      rw [zpow_natCast]
      exact reg_poly p.2)
    map_add' p q := by
      ext x
      exact congrFun (map_add poly p.val q.val) x
    map_smul' a p := by
      ext x
      change poly (a • p.val) x =
        (prod.fst : Sp A ⨯ PSpace ι ⟶ Sp A).spCoord a x * poly p.val x
      rw [MvPolynomial.smul_eq_C_mul, map_mul, poly_C]
      rfl }

@[simp] lemma twistPoly_apply (d : ℕ) (p) (x) (u) :
    twistPoly A ι d p x u = poly p.1 x := rfl

/-- Projective-space cohomology of twists over any ring.
`vanish`: the only possible contributions are
* degree 0 if d ≥ 0;
* top degree (#ι − 1) if d ≤ −#ι;

both requiring #ι > 0. Global sections in the first case are given by
homogeneous polynomials. In positive dimension we also get duality
by multiplication. -/
structure TwistCohom : Prop where
  finite (d i : ℤ) :
    letI := (twistModule A ι d).scalar (planeSections A ι)
    Module.Finite A ((twistModule A ι d).H i)
  vanish (d i : ℤ)
    (h₀ : 0 < Nat.card ι → i = 0 → d < 0)
    (hn : 0 < Nat.card ι → i = (Nat.card ι : ℤ) - 1 → -(Nat.card ι : ℤ) < d) :
    Subsingleton ((twistModule A ι d).H i)
  poly (hn : 0 < Nat.card ι) (d : ℕ) : Bijective (twistPoly A ι d)
  duality (hn : 1 < Nat.card ι) :
    (twistLine A ι).HasDuality (planeSections A ι) ((Nat.card ι : ℤ) - 1)
      (-(Nat.card ι : ℤ))

/-- Twist cohomology on projective space over a commutative ring. -/
class PSpaceCohom : Prop where
  twistCohom (A ι : Type) [CommRing A] [Finite ι] : TwistCohom A ι

export PSpaceCohom (twistCohom)

end QC
end AbcDConjecture.Transcendence
