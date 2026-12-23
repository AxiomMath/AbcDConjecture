/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Deep.Comonad.Basic
public import AbcDConjecture.Transcendence.Deep.Comonad.Finite
public import AbcDConjecture.Transcendence.Deep.Lisse.Near
public import AbcDConjecture.Transcendence.Geo.Log.RingCoact
public import AbcDConjecture.Transcendence.Geo.ModSh.Coact
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Generates
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Multi
public import AbcDConjecture.Transcendence.Geo.ModSh.Pi
public import AbcDConjecture.Transcendence.Geo.ModSh.Tensor
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Geom
public import AbcDConjecture.Transcendence.Geo.Wedge.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import AbcDConjecture.Transcendence.Geo.ModSh.Sections
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Exterior powers of sheaf modules

The stalk of `M.exterior n` at `p` is `⋀[R p]^n (M p)`. The universal alternating map is the
exterior product on stalks, and the construction is natural for linear maps and compatible with
change of scalars. The wedge product sends factors of degrees `a` and `b` to degree `a + b`.
-/

@[expose] public section

noncomputable section

namespace AbcDConjecture.Transcendence.ModSh

open Site (G)
open exteriorPower (ιMulti)

variable {X : Site} {R : RingSh X}

section

variable (M : ModSh R) (n : ℕ)

namespace Exterior

def delta (p : X.pt) :
    (⋀[R p]^n (M p)) →ₛₗ[R.coact p] G (fun q ↦ ⋀[R q]^n (M q)) p :=
  Wedge.liftComp (M.coact p) (G.mapAlt (fun q ↦ ιMulti (R q) n))

lemma delta_wedge (p : X.pt) (v : Fin n → M p) :
    delta M n p (ιMulti (R p) n v) =
      G.map (fun q ↦ ιMulti (R q) n) ((pi (fun _ : Fin n ↦ M)).coact p v) := by
  rw [delta, Wedge.liftComp_wedge, coact_pi]
  rfl

lemma coaction : G.IsCoaction (fun p ↦ delta M n p) :=
  isCoaction_of_map_span (delta M n) (pi (fun _ : Fin n ↦ M)).sheets
    (fun p ↦ ιMulti (R p) n) (delta_wedge M n) (fun _ ↦ exteriorPower.ιMulti_span ..)

end Exterior

abbrev exterior : ModSh R :=
  ofCoact _ (Exterior.coaction M n)

def wedgeSh : M.Alt (M.exterior n) (Fin n) where
  stalk p := ιMulti (R p) n
  good := (Sheets.map_iff_coact ..).mpr fun p v ↦ by
    change (M.exterior n).coact p _ = _
    unfold exterior
    rw [coact_ofCoact]
    exact Exterior.delta_wedge M n p v

@[simp] lemma wedgeSh_stalk (p : X.pt) :
    M.wedgeSh n p = ιMulti (R p) n := rfl

lemma generates_wedge :
    Generates (M.exterior n) (pi (fun _ : Fin n ↦ M)).sheets (fun p ↦ ιMulti (R p) n) :=
  ⟨(M.wedgeSh n).good, fun _ ↦ exteriorPower.ιMulti_span ..⟩

end

variable {M : ModSh R} {N : ModSh R} {n : ℕ}

def Alt.lift (f : M.Alt N (Fin n)) : (M.exterior n).Hom N where
  stalk p := exteriorPower.alternatingMapLinearEquiv (f p)
  good := ((M.generates_wedge n).map_iff N _).mpr (by
    simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact f.good)

@[simp] lemma Alt.lift_stalk (f : M.Alt N (Fin n)) (p : X.pt) :
    f.lift p = exteriorPower.alternatingMapLinearEquiv (f p) := rfl

lemma Alt.lift_wedge (f : M.Alt N (Fin n)) (p : X.pt) (v : Fin n → M p) :
    f.lift p (ιMulti (R p) n v) = f p v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti ..

lemma Hom.exterior_ext {f g : (M.exterior n).Hom N}
    (h : ∀ p v, f p (ιMulti (R p) n v) = g p (ιMulti (R p) n v)) :
    f = g :=
  Hom.ext (funext fun p ↦ exteriorPower.linearMap_ext (AlternatingMap.ext (h p)))

@[simp] lemma Alt.postcomp_lift (f : M.Alt N (Fin n)) :
    (M.wedgeSh n).postcomp f.lift = f := by
  ext p v
  exact f.lift_wedge p v

@[simp] lemma Alt.lift_postcomp (f : (M.exterior n).Hom N) :
    ((M.wedgeSh n).postcomp f).lift = f :=
  Hom.exterior_ext fun _ _ ↦ Alt.lift_wedge ..

def Hom.exterior (f : M.Hom N) (n : ℕ) : (M.exterior n).Hom (N.exterior n) where
  stalk p := exteriorPower.map n (f p)
  good := ((M.generates_wedge n).map_iff _ _).mpr (by
    simp only [exteriorPower.map_apply_ιMulti]
    exact ((N.wedgeSh n).precomp f).good)

@[simp] lemma Hom.exterior_stalk (f : M.Hom N) (p : X.pt) :
    f.exterior n p = exteriorPower.map n (f p) := rfl

@[simp] lemma Hom.exterior_id :
    (Hom.id M).exterior n = Hom.id (M.exterior n) :=
  Hom.ext (funext fun _ ↦ exteriorPower.map_id)

def Equiv.exterior (e : M.Equiv N) (n : ℕ) : (M.exterior n).Equiv (N.exterior n) where
  stalk p := Wedge.congr n (e p)
  good := (e.toHom.exterior n).good

@[simp] lemma Equiv.exterior_stalk (e : M.Equiv N) (p : X.pt) :
    e.exterior n p = Wedge.congr n (e p) := rfl

section

variable (M) {a b : ℕ}

def exteriorZero : (M.exterior 0).Equiv R.self where
  stalk p := exteriorPower.zeroEquiv (R p) (M p)
  good := ((M.generates_wedge 0).map_iff R.self
    (fun p ↦ (exteriorPower.zeroEquiv (R p) (M p)).toLinearMap)).mpr (by
      simp only [LinearEquiv.coe_coe, exteriorPower.zeroEquiv_ιMulti]
      exact fun _ _ _ ↦ R.good_one)

def exteriorOne : (M.exterior 1).Equiv M where
  stalk p := exteriorPower.oneEquiv (R p) (M p)
  good := ((M.generates_wedge 1).map_iff M
    (fun p ↦ (exteriorPower.oneEquiv (R p) (M p)).toLinearMap)).mpr (by
      simp only [LinearEquiv.coe_coe, exteriorPower.oneEquiv_ιMulti]
      exact fun _ _ h ↦ h 0)

@[simp] lemma exteriorZero_stalk (p : X.pt) : M.exteriorZero p = exteriorPower.zeroEquiv _ _ := rfl
@[simp] lemma exteriorOne_stalk (p : X.pt) : M.exteriorOne p = exteriorPower.oneEquiv _ _ := rfl

def wedgeMul (h : a + b = n) : (M.exterior a).Pairing (M.exterior b) (M.exterior n) where
  stalk p := Wedge.mul h
  good := ((M.generates_wedge a).map₂_iff (M.generates_wedge b) _ _).mpr (by
    simp only [Wedge.mul_wedge]
    intro U v w hv hw
    apply (M.wedgeSh n).good
    intro i
    simp only [Function.comp_apply]
    cases Fin.cast h.symm i using Fin.addCases with
    | left j => simpa using hv j
    | right j => simpa using hw j)

@[simp] lemma wedgeMul_stalk (h : a + b = n) (p : X.pt) :
    M.wedgeMul h p = Wedge.mul h := rfl

end

namespace Map

variable {Y : Site} {S : RingSh Y} {A : ModSh S} {f : Geom X Y} {φ : RingSh.Map f S R}

lemma exterior_ext {u v : Map φ (A.exterior n) M}
    (h : ∀ p w, u p (ιMulti (S (f p)) n w) = v p (ιMulti (S (f p)) n w)) :
    u = v :=
  Map.ext (funext fun p ↦ Wedge.ext (h p))

lemma exterior_map_iff (u : ∀ p, (⋀[S (f p)]^n (A (f p))) →ₛₗ[φ p] M p) :
    (f.pullSheets (A.exterior n).sheets).Map M.sheets (fun p ↦ u p) ↔
      (ModSh.pi (fun _ : Fin n ↦ f.pullMod A)).sheets.Map M.sheets
        (fun p v ↦ u p (ιMulti (S (f p)) n v)) := by
  rw [(A.generates_wedge n).map_pull_iff M φ u, sheets_pi, Geom.pull_pi]
  exact Iff.rfl

def exterior (u : Map φ A M) (n : ℕ) : Map φ (A.exterior n) (M.exterior n) where
  stalk p := Wedge.mapₛₗ n (u p)
  good := (exterior_map_iff _).mpr (by
    simp only [Wedge.mapₛₗ_wedge]
    exact fun _ _ h ↦ (M.wedgeSh n).good (fun i ↦ u.good (h i)))

@[simp] lemma exterior_stalk (u : Map φ A M) (p : X.pt) :
    u.exterior n p = Wedge.mapₛₗ n (u p) := rfl

lemma exterior_wedge (u : Map φ A M) (p : X.pt) (v : Fin n → A (f p)) :
    u.exterior n p (ιMulti (S (f p)) n v) = ιMulti (R p) n (u p ∘ v) :=
  Wedge.mapₛₗ_wedge ..

@[simp] lemma exterior_id : (Map.id M).exterior n = Map.id (M.exterior n) :=
  exterior_ext fun p v ↦ exterior_wedge (Map.id M) p v

end Map
end AbcDConjecture.Transcendence.ModSh
