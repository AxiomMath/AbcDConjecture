/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Local
public import AbcDConjecture.Transcendence.Geo.Smooth.RingTangentDefs

/-! # Relative tangent vectors at points of a scheme

A tangent vector is a derivation on the stalk. Applying it to the germ of a raw function
defines `v.raw`.
-/

@[expose] public section
noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S T : Scheme.{u}} {k : Type u} [CommRing k] [IsLocalRing k]

/-- Relative tangent vectors to `f` at `x`. -/
abbrev Tangent (f : X ⟶ S) (x : X.pt k) :=
  ((f.stalkMap x.support).hom).Tangent x.evalOs

variable {f : X ⟶ S} {g : Y ⟶ T} {x : X.pt k} {y : Y.pt k}

namespace Tangent

def raw (v : f.Tangent x) (s : X.Raw) : k :=
  v (s x.support)

lemma ext_regAt {v w : f.Tangent x}
    (h : ∀ s, X.RegAt x.support s → v.raw s = w.raw s) : v = w := by
  apply RingHom.Tangent.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact h s hs

lemma ext_raw {v w : f.Tangent x} (h : ∀ s, v.raw s = w.raw s) : v = w :=
  ext_regAt fun s _ ↦ h s

variable (v w : f.Tangent x)

lemma raw_apply (s : X.Raw) : v.raw s = v (s x.support) := rfl

@[simp] lemma zero_raw (s : X.Raw) : (0 : f.Tangent x).raw s = 0 := rfl
@[simp] lemma add_raw (s : X.Raw) : (v + w).raw s = v.raw s + w.raw s := rfl
@[simp] lemma sub_raw (s : X.Raw) : (v - w).raw s = v.raw s - w.raw s := rfl
@[simp] lemma neg_raw (s : X.Raw) : (-v).raw s = -v.raw s := rfl
@[simp] lemma smul_raw (c : k) (s : X.Raw) : (c • v).raw s = c * v.raw s := rfl

@[simp]
lemma raw_base (s : S.Raw) : v.raw (f.rawMap s) = 0 :=
  RingHom.Tangent.base v _

@[simp] lemma raw_zero : v.raw 0 = 0 := map_zero v
@[simp] lemma raw_one : v.raw 1 = 0 := RingHom.Tangent.one v
@[simp] lemma raw_add (s t : X.Raw) : v.raw (s + t) = v.raw s + v.raw t :=
  map_add v (s _) (t _)
@[simp] lemma raw_sub (s t : X.Raw) : v.raw (s - t) = v.raw s - v.raw t :=
  map_sub v (s _) (t _)
lemma raw_mul (s t : X.Raw) :
    v.raw (s * t) = x.eval s * v.raw t + x.eval t * v.raw s :=
  RingHom.Tangent.leibniz v (s _) (t _)

end Tangent

/-- Differential of `a`, relative to a base map `b`. -/
def dPt (a : X ⟶ Y) (b : S ⟶ T) {f : X ⟶ S} {g : Y ⟶ T}
    (h : a ≫ g = f ≫ b) (e : a.pt x = y) :
    f.Tangent x →ₗ[k] g.Tangent y := by
  subst y
  have eq : b (f x.support) = g (a x.support) :=
    congrArg (fun c : X ⟶ T ↦ c x.support) h.symm
  have sq : (a.stalkMap x.support).hom.comp (g.stalkMap (a x.support)).hom =
      (f.stalkMap x.support).hom.comp (b.stalkMapAt _ _ eq) := by
    refine (a.comp_stalkMapAt g x.support _ _ rfl rfl).symm.trans
      (Eq.trans ?_ (f.comp_stalkMapAt b x.support _ _ rfl eq))
    simp only [h]
  exact RingHom.Tangent.push (b.stalkMapAt _ _ eq) (a.stalkMap x.support).hom sq
    (Scheme.pt.evalOs_pt a x).symm

@[simp]
lemma dPt_raw (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = y) (v : f.Tangent x) (s : Y.Raw) :
    (a.dPt b h e v).raw s = v.raw (a.rawMap s) := by
  subst y
  rfl

end AlgebraicGeometry.Scheme.Hom

end AbcDConjecture
