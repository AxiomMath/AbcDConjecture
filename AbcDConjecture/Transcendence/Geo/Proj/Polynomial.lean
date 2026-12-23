/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Proj.Tautological
public import AbcDConjecture.Transcendence.Geo.Point.Local

/-!
# Evaluating polynomials

`f.polyRaw s` evaluates a polynomial over `R` on a family of raw functions on `T` relative to
`f : T ⟶ Sp R`. Evaluating a homogeneous polynomial on sections of a line bundle gives a section of
the corresponding power.

In particular we have `PSpace.poly`, taking values in `(Sp R ⨯ PSpace ι).Raw`, and
`PSpace.chartPoly` for the corresponding functions on an affine chart.
Any function there arises from a homogeneous polynomial.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory Limits AbcDConjecture.Transcendence

namespace AlgebraicGeometry

variable {T T' : Scheme.{0}} {ι R A : Type} [CommRing R] [CommRing A] {d : ℕ}

namespace Scheme

open MvPolynomial

namespace Hom

/-- Polynomial evaluation on raw sections. -/
def polyRaw (f : T ⟶ Sp R) (s : ι → T.Raw) :
    MvPolynomial ι R →+* T.Raw :=
  eval₂Hom f.spCoord s

variable (f : T ⟶ Sp R) (s : ι → T.Raw)

@[simp] theorem polyRaw_C (a : R) : f.polyRaw s (C a) = f.spCoord a :=
  eval₂_C ..

@[simp] theorem polyRaw_X (i : ι) : f.polyRaw s (X i) = s i :=
  eval₂_X ..

theorem polyRaw_scale {p : MvPolynomial ι R} (hp : p.IsHomogeneous d) (v : T.Raw) :
    f.polyRaw (fun i => v * s i) p = v ^ d * f.polyRaw s p :=
  PSpace.hom_eval_scale hp _ _ _ (by simp) (by simp)

variable {s} {L : T.Line} {x : T} {p : MvPolynomial ι R}

theorem regAt_polyRaw (hs : ∀ i, T.RegAt x (s i)) (p : MvPolynomial ι R) :
    T.RegAt x (f.polyRaw s p) := by
  induction p using MvPolynomial.induction_on with
  | C => rw [polyRaw_C]; exact f.regAt_spCoord ..
  | add _ _ ha hb => rw [map_add]; exact ha.add hb
  | mul_X _ i ha => rw [map_mul, polyRaw_X]; exact ha.mul (hs i)

theorem regAt_polyRaw_hom (hp : p.IsHomogeneous d) (hs : ∀ i, L.RegAt x (s i)) :
    (L ^ d).RegAt x (f.polyRaw s p) := by
  obtain ⟨u, hu⟩ := L.exists_frame' x
  have hv : (L ^ d).RegAt x (u ^ d : T.Rawˣ).val := hu.pow d
  rw [hv.frame_iff', ← inv_pow, Units.val_pow_eq_pow_val, ← f.polyRaw_scale _ hp]
  exact f.regAt_polyRaw (fun i => hu.frame_iff'.mp (hs i)) _

theorem reg_polyRaw (hp : p.IsHomogeneous d) (hs : ∀ i, L.Reg (s i)) :
    (L ^ d).Reg (f.polyRaw s p) :=
  fun _ => f.regAt_polyRaw_hom hp fun i => hs i _

end Hom

end Scheme

namespace PSpace

open MvPolynomial

local notation "P" => Sp R ⨯ PSpace ι
local notation "π" => (prod.fst : P ⟶ Sp R)

/-- Homogeneous-coordinate polynomial evaluation on relative projective space. -/
def poly : MvPolynomial ι R →+* (P).Raw :=
  (π).polyRaw (relX _)

@[simp] theorem poly_C (a : R) : poly (C a) = (π).spCoord a :=
  Scheme.Hom.polyRaw_C ..

@[simp] theorem poly_X (i : ι) :
    poly (MvPolynomial.X i) = relX (Sp R) i :=
  Scheme.Hom.polyRaw_X ..

variable {p : MvPolynomial ι R}

theorem reg_poly (hp : p.IsHomogeneous d) :
    (relO1 (Sp R) ι ^ d).Reg (poly p) :=
  (π).reg_polyRaw hp (reg_relX _)

variable (i : ι)
local notation "U" => relChart (Sp R) i

/-- Polynomial evaluation dehomogenized on the affine chart. -/
def chartPoly : MvPolynomial ι R →+* Γ(P, U) :=
  eval₂Hom (((π).appLE ⊤ U le_top).hom.comp Sp.global.toRingHom)
    (relRatio (Sp R) i)

@[simp] theorem chartPoly_X (j : ι) :
    chartPoly i (MvPolynomial.X j) = relRatio (Sp R) i j :=
  eval₂_X ..

theorem chartPoly_C (a : R) :
    chartPoly i (C a) = (π).appLE ⊤ U le_top (Sp.global a) :=
  eval₂_C ..

theorem chartPoly_rename (p : MvPolynomial {j // j ≠ i} R) :
    chartPoly i (rename Subtype.val p) =
      relChartSpecEquiv (CommRingCat.of R) i p := by
  induction p using MvPolynomial.induction_on with
  | C =>
    rw [rename_C, chartPoly_C, relChartSpecEquiv_C]
    rfl
  | add => simp only [map_add, *]
  | mul_X _ _ h => rw [map_mul, rename_X, map_mul, h, chartPoly_X, map_mul, relChartSpecEquiv_X]

theorem chartPoly_surjective :
    Function.Surjective (chartPoly i (R := R)) := by
  intro s
  obtain ⟨p, rfl⟩ := (relChartSpecEquiv (CommRingCat.of R) i).surjective s
  exact ⟨_, chartPoly_rename i p⟩

end PSpace
end AlgebraicGeometry

end AbcDConjecture
