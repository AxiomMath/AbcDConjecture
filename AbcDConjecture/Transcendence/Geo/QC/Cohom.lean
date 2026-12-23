/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Cx.Exact
public import AbcDConjecture.Transcendence.Geo.ModSh.Defs
public import AbcDConjecture.Transcendence.Geo.ModSh.Map
public import AbcDConjecture.Transcendence.Geo.ModSh.Pi
public import AbcDConjecture.Transcendence.Geo.ModSh.Sections
public import AbcDConjecture.Transcendence.Geo.ModSh.Sub
public import AbcDConjecture.Transcendence.Geo.QC.Scalar
public import AbcDConjecture.Transcendence.Geo.Topos.AbCohom
public import AbcDConjecture.Transcendence.Geo.Topos.AbLES
public import AbcDConjecture.Transcendence.Geo.Topos.AbMaps
public import AbcDConjecture.Transcendence.Geo.Topos.AbSingle
public import AbcDConjecture.Transcendence.Geo.Topos.Basic
public import AbcDConjecture.Transcendence.Geo.Topos.CxSh
public import AbcDConjecture.Transcendence.Geo.Topos.Defs
public import AbcDConjecture.Transcendence.Geo.Topos.Geom
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cohomology for sheaves of modules

The cohomology of a sheaf of modules is the cohomology of its underlying abelian sheaf. A ring map
into the global sections of the scalar sheaf induces an action on cohomology over any open.

Maps of modules induce additive maps on cohomology and linear maps under compatible scalar actions.
Short exact sequences give long exact sequences.

-/

@[expose] public section
noncomputable section

namespace AbcDConjecture.Transcendence

open Function

namespace ModSh

variable {S T Z : Site}
variable {R : RingSh S} {P : RingSh T} {Q : RingSh Z}
variable {f : Geom T S} {g : Geom Z T}
variable {φ : RingSh.Map f R P} {ψ : RingSh.Map g P Q}
variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}
variable {U : Sh S} {U' : Sh S} {U'' : Sh S}
variable {V : Sh T} {V' : Sh T} {W : Sh Z}

section
variable (M : ModSh R)

/-- Module cohomology (over any sheet). -/
abbrev HOn := M.ab.HOn

/-- Module cohomology. -/
abbrev H := M.ab.H

lemma H_neg {i : ℤ} (h : i < 0) : Subsingleton (M.H i) := M.ab.H_neg h

abbrev AcyclicOn := M.ab.AcyclicOn
abbrev Acyclic := M.ab.Acyclic

def resH (k : U'.Hom U) (i : ℤ) : M.HOn U i →+ M.HOn U' i := M.ab.resH k i

@[simp] lemma resH_id (U : Sh S) (i : ℤ) : M.resH U.sheets.id i = .id _ :=
  AbSh.resH_id i

/-- Use `hZeroOnSec` for cohomology over an object. -/
def hZeroOn (U : Sh S) : M.Over U.sheets ≃+ M.HOn U 0 := M.ab.hZeroOn U

def hZeroOnSec (U : S.Obj) : M.Sec U ≃+ M.HOn (S.yon U) 0 := M.hZeroOn (S.yon U)

def hZero : M.Sections ≃+ M.H 0 := M.ab.hZero

variable (α : A →+* R.Sections)

lemma hZero_smul (a : A) (s) :
    letI := M.scalar α
    M.hZero (α a • s) = a • M.hZero s :=
  letI := M.scalar α
  M.ab.hZero_smul a s

def hZeroLinear :
    letI := Module.compHom M.Sections α
    letI := M.scalar α
    M.Sections ≃ₗ[A] M.H 0 :=
  letI := Module.compHom M.Sections α
  letI := M.scalar α
  { M.hZero with map_smul' := M.hZero_smul α }

end

variable {M : ModSh R} {M' : ModSh R} {M'' : ModSh R}
variable {N : ModSh P} {N' : ModSh P} {L : ModSh Q}

namespace Hom

def HOn (u : M.Hom M') (U : Sh S) (i : ℤ) : M.HOn U i →+ M'.HOn U i :=
  u.ab.HOn U i

def H (u : M.Hom M') (i : ℤ) : M.H i →+ M'.H i :=
  u.ab.H i

lemma H_hZero (u : M.Hom M') (s) :
    u.H 0 (M.hZero s) = M'.hZero (u.sections s) :=
  u.ab.H_hZero s

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id M).HOn U i = .id _ :=
  AbSh.Hom.id_HOn U i

@[simp] lemma id_H (i : ℤ) : (id M).H i = .id _ := AbSh.Hom.id_H i

lemma comp_HOn (v : M'.Hom M'') (u : M.Hom M') (U : Sh S) (i : ℤ) :
    (v.comp u).HOn U i = (v.HOn U i).comp (u.HOn U i) :=
  v.ab.comp_HOn u.ab U i

lemma comp_H (v : M'.Hom M'') (u : M.Hom M') (i : ℤ) :
    (v.comp u).H i = (v.H i).comp (u.H i) :=
  v.ab.comp_H u.ab i

@[simp] lemma zero_HOn (U : Sh S) (i : ℤ) : (0 : M.Hom M').HOn U i = 0 :=
  AbSh.Hom.zero_HOn U i

@[simp] lemma zero_H (i : ℤ) : (0 : M.Hom M').H i = 0 := AbSh.Hom.zero_H i

lemma add_HOn (u v : M.Hom M') (U : Sh S) (i : ℤ) :
    (u + v).HOn U i = u.HOn U i + v.HOn U i :=
  u.ab.add_HOn v.ab U i

lemma add_H (u v : M.Hom M') (i : ℤ) : (u + v).H i = u.H i + v.H i :=
  u.ab.add_H v.ab i

def HOnAdd (U : Sh S) (i : ℤ) : M.Hom M' →+ (M.HOn U i →+ M'.HOn U i) where
  toFun u := u.HOn U i
  map_zero' := zero_HOn U i
  map_add' u v := add_HOn u v U i

lemma sum_HOn {ι : Type*} (s : Finset ι) (u : ι → M.Hom M') (U : Sh S) (i : ℤ) :
    (∑ j ∈ s, u j).HOn U i = ∑ j ∈ s, (u j).HOn U i :=
  map_sum (HOnAdd U i) u s

variable (u : M.Hom M') (α : A →+* R.Sections)

lemma HOn_smul (U : Sh S) (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.HOn U i (a • x) = a • u.HOn U i x :=
  letI := M.scalar α
  letI := M'.scalar α
  (u.linear_ab α).HOn_smul U i a x

lemma H_smul (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.H i (a • x) = a • u.H i x :=
  letI := M.scalar α
  letI := M'.scalar α
  (u.linear_ab α).H_smul i a x

def HLinear (i : ℤ) :
    letI := M.scalar α
    letI := M'.scalar α
    M.H i →ₗ[A] M'.H i :=
  letI := M.scalar α
  letI := M'.scalar α
  ⟨u.H i, u.H_smul α i⟩

end Hom

/-- Multiply a sheaf by a global section. -/
def smulEnd (M : ModSh R) (a : R.Sections) : M.Hom M where
  stalk p := a p () • LinearMap.id
  good _ _ hx := M.good_smul (a.isGlobal _) hx

lemma smulEnd_H (α : A →+* R.Sections) (a : A) (i : ℤ) (x) :
    letI := M.scalar α
    (M.smulEnd (α a)).H i x = a • x :=
  letI := M.scalar α
  M.ab.smulMap_H a i x

namespace Map

@[implicit_reducible] def arrow (u : Map φ M N) : M.ab.Arrow N.ab :=
  .ofHom f u.ab

def HOn (u : Map φ M N) (k : Sh.Piece f U V) (i : ℤ) :
    M.HOn U i →+ N.HOn V i := u.arrow.HOn k i

def H (u : Map φ M N) (i : ℤ) : M.H i →+ N.H i := u.arrow.H i

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id M).HOn (.id U) i = .id _ :=
  AbSh.Arrow.id_HOn i

@[simp] lemma id_H (i : ℤ) : (id M).H i = .id _ := AbSh.Arrow.id_H i

variable (u : Map φ M N)
variable {α : A →+* R.Sections} {β : B →+* P.Sections}
variable (h : φ.LiesOver σ α β)
include h

lemma semilinear_arrow :
    letI := M.scalar α
    letI := N.scalar β
    u.arrow.Semilinear σ :=
  u.semilinear_ab h

lemma H_smul (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.H i (a • x) = σ a • u.H i x :=
  letI := M.scalar α
  letI := N.scalar β
  (u.semilinear_arrow h).H_smul i a x

def HLinear (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    M.H i →ₛₗ[σ] N.H i :=
  letI := M.scalar α
  letI := N.scalar β
  ⟨u.H i, u.H_smul h i⟩

end Map

/-! ### Finite direct sums -/

section
variable {ι : Type*} (D : ι → ModSh R)

section
variable [Fintype ι] [DecidableEq ι]

lemma sum_single_comp_proj :
    ∑ j, (single D j).comp (proj D j) = .id _ := by
  ext p x j
  simp

lemma piHOn_left (U : Sh S) (i : ℤ) (x : (pi D).HOn U i) :
    ∑ j, (single D j).HOn U i ((proj D j).HOn U i x) = x := by
  have e := congrArg (fun u => u.HOn U i x) (sum_single_comp_proj D)
  simpa only [Hom.sum_HOn, Hom.comp_HOn, Hom.id_HOn, AddMonoidHom.finsetSum_apply] using! e

lemma piHOn_right (U : Sh S) (i : ℤ) (x : ∀ j, (D j).HOn U i) (j : ι) :
    (proj D j).HOn U i (∑ k, (single D k).HOn U i (x k)) = x j := by
  rw [map_sum]
  simp only [← AddMonoidHom.comp_apply, ← Hom.comp_HOn]
  rw [Finset.sum_eq_single j]
  · have : (proj D j).comp (single D j) = .id _ := by ext; simp
    simp [this]
  · intro k _ h
    have : (proj D j).comp (single D k) = 0 := by ext; simp [h.symm]
    simp [this]
  · simp
end

variable [Finite ι]

def piHOn (U : Sh S) (i : ℤ) : (pi D).HOn U i ≃+ (∀ j, (D j).HOn U i) := by
  classical
  letI := Fintype.ofFinite ι
  exact {
    toFun x j := (proj D j).HOn U i x
    map_add' x y := funext (fun j => map_add ((proj D j).HOn U i) x y)
    invFun x := ∑ j, (single D j).HOn U i (x j)
    left_inv := piHOn_left D U i
    right_inv x := funext (piHOn_right D U i x) }

def piH (i : ℤ) : (pi D).H i ≃+ (∀ j, (D j).H i) :=
  piHOn D (Sh.const S Unit) i

variable (α : A →+* R.Sections)

def piHOnLinear (U : Sh S) (i : ℤ) :
    letI := (pi D).scalar α
    letI := fun j => (D j).scalar α
    (pi D).HOn U i ≃ₗ[A] (∀ j, (D j).HOn U i) :=
  letI := (pi D).scalar α
  letI := fun j => (D j).scalar α
  { piHOn D U i with
    map_smul' a x := funext fun j => (proj D j).HOn_smul α U i a x }

def piHLinear (i : ℤ) :
    letI := (pi D).scalar α
    letI := fun j => (D j).scalar α
    (pi D).H i ≃ₗ[A] (∀ j, (D j).H i) :=
  piHOnLinear D α _ i

variable {D} {E : ι → ModSh P}

end

/-! ### Isomorphisms -/

lemma Hom.bijective_H (u : M.Hom M') (h : ∀ p, Bijective (u p)) (i : ℤ) :
    Bijective (u.H i) :=
  u.ab.bijective_H h i

/-! ### Exact sequences -/

structure ShortExact (u : M.Hom M') (v : M'.Hom M'') : Prop where
  inj (p : S.pt) : Injective (u p)
  exact (p : S.pt) : Exact (u p) (v p)
  surj (p : S.pt) : Surjective (v p)

lemma Hom.shortExact_ker (u : M.Hom M') (h : ∀ p, Surjective (u p)) :
    ShortExact u.ker.subtype u where
  inj _ := Subtype.val_injective
  exact p x := ⟨fun hx => ⟨⟨x,hx⟩, rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩
  surj := h

namespace ShortExact

variable {u : M.Hom M'} {v : M'.Hom M''}
variable (s : ShortExact u v)
include s

lemma ab : AbSh.ShortExact u.ab v.ab := ⟨s.inj, s.exact, s.surj⟩

/-- Boundary map (take differential of a lift in Godement cochains). -/
def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.HOn U i →+ M.HOn U j :=
  s.ab.connOn U h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.H i →+ M.H j :=
  s.ab.conn h

lemma lesOn (U : Sh S) : Cx.LES (u.HOn U) (v.HOn U) (s.connOn U) := s.ab.lesOn U

lemma les : Cx.LES u.H v.H s.conn := s.ab.les

variable {i j : ℤ}

section
variable (α : A →+* R.Sections)

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connOn U h (a • x) = a • s.connOn U h x :=
  letI := M.scalar α
  letI := M'.scalar α
  letI := M''.scalar α
  s.ab.connOn_smul (u.linear_ab α) (v.linear_ab α) U h a x

lemma conn_smul (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.conn h (a • x) = a • s.conn h x :=
  s.connOn_smul α (Sh.const S Unit) h a x

def connLinear (h : i + 1 = j) :
    letI := M.scalar α
    letI := M''.scalar α
    M''.H i →ₗ[A] M.H j :=
  letI := M.scalar α
  letI := M''.scalar α
  ⟨s.conn h, s.conn_smul α h⟩

end

lemma surjective_sections (h : M.Acyclic) : Surjective v.sections :=
  s.ab.surjective_onSection_of_acyclicOn h

end ShortExact

end ModSh
end AbcDConjecture.Transcendence
