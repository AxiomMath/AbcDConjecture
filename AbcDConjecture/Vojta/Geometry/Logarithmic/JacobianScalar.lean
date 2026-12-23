/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Vojta.Geometry.Logarithmic.DeterminantLine
public import AbcDConjecture.Transcendence.Geo.ModSh.ExteriorTop
public import AbcDConjecture.Transcendence.Geo.ModSh.Pull
public import AbcDConjecture.Transcendence.Geo.Proj.LineBC
public import Mathlib.LinearAlgebra.Determinant
import AbcDConjecture.Transcendence.Geo.ModSh.Determinant
import AbcDConjecture.Transcendence.Geo.Proj.TwistQC
import AbcDConjecture.Transcendence.Geo.QC.Push

/-!
# The determinant line and Jacobian scalar

The determinant line of a rank-`n` vector bundle is multiplicative in exact sequences. After
identifying it with a framed line, volumes are regular sections. The conversion factor under a
bundle map is the Jacobian scalar, regular in the ratio of determinant lines.
-/

@[expose] public section
noncomputable section

open AbcDConjecture _root_.AlgebraicGeometry CategoryTheory

namespace AbcDConjecture.Transcendence.ModSh

open LineBundle

variable {X Y : Scheme.{0}} {M N P : ModSh X.𝒪}

variable {n : ℕ}

lemma VBOfRank.detLine_spec (h : M.VBOfRank n) :
    Nonempty ((M.exterior n).Equiv M.detLine.toMod) := by
  obtain ⟨L, ⟨e⟩⟩ := exists_lineBundle_iff.mpr (fun x =>
    (h.exterior_top x).reindex (Fintype.equivOfCardEq (β := Unit) (by simp)))
  cases isEmpty_or_nonempty (↥X)
  · rw [show M.detLine = L from LineBundle.ext (fun x => isEmptyElim x)]
    exact ⟨e.symm⟩
  · let x : X := Classical.ofNonempty
    suffices ∀ n, M.VBOfRank n → Nonempty ((M.exterior n).Equiv M.detLine.toMod)
      from this n h
    unfold detLine
    refine Classical.epsilon_spec (p := fun L : X.Line => ∀ n, M.VBOfRank n →
      Nonempty ((M.exterior n).Equiv L.toMod)) ⟨L, ?_⟩
    intro m hm
    have : Nontrivial (X.𝒪.stalk x) := inferInstanceAs (Nontrivial (X.presheaf.stalk x))
    rw [← hm.finrank x, h.finrank x]
    exact ⟨e.symm⟩

def VBOfRank.detEquiv (h : M.VBOfRank n) :
    (M.exterior n).Equiv M.detLine.toMod :=
  h.detLine_spec.some

lemma detLine_zero_rank (h : M.VBOfRank 0) : M.detLine.Isomorphic 1 := by
  rw [isomorphic_iff_equiv, toMod_one]
  exact ⟨h.detEquiv.symm.trans M.exteriorZero⟩

lemma detLine_exact {a b c : ℕ} (u : M.Hom N) (v : N.Hom P)
    (hu : ∀ x, Function.Injective (u x))
    (he : ∀ x, Function.Exact (u x) (v x))
    (hv : ∀ x, Function.Surjective (v x))
    (hM : M.VBOfRank a) (hN : N.VBOfRank b) (hP : P.VBOfRank c) (hr : a + c = b) :
    N.detLine.Isomorphic (M.detLine * P.detLine) := by
  rw [isomorphic_iff_equiv, toMod_mul]
  exact ⟨hN.detEquiv.symm.trans <|
    (detExact u v hu he hv hM.exists_basis hP.exists_basis hr).symm.trans <|
    (hM.detEquiv.tensor hP.detEquiv).trans <|
    tensorTwist _ _⟩

open Module

namespace VBOfRank

variable (h : M.VBOfRank n) {x : X}

abbrev detLinearEquiv (h : M.VBOfRank n) (x : X) :
    ⋀[(X.presheaf.stalk x)]^n (M x) ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
  h.detEquiv x

def volume (h : M.VBOfRank n) (x : X) :
    M x [⋀^Fin n]→ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
  (h.detLinearEquiv x).toLinearMap.compAlternatingMap (exteriorPower.ιMulti _ n)

lemma regAt_volume {t : Fin n → M.Raw} (ht : ∀ i, M.RegAt x (t i)) :
    M.detLine.RegAt x (fun y => h.volume y (fun i => t i y)) :=
  h.detEquiv.toHom.regAt (M.regAt_wedge ht)

lemma volume_basis (b : Basis (Fin n) (X.presheaf.stalk x) (M x)) (v : Fin n → M x) :
    h.volume x v = h.volume x b * b.det v :=
  DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b (h.volume x)) v

lemma isUnit_volume_basis (b : Basis (Fin n) (X.presheaf.stalk x) (M x)) :
    IsUnit (h.volume x b) := by
  obtain ⟨w, e⟩ := (h.detLinearEquiv x).surjective 1
  refine isUnit_iff_exists_inv'.mpr ⟨Wedge.volume b w, ?_⟩
  change Wedge.volume b w • h.detLinearEquiv x (exteriorPower.ιMulti _ n b) = _
  rw [← map_smul, Wedge.volume_smul, e]

lemma isUnit_volume_iff (v : Fin n → M x) :
    IsUnit (h.volume x v) ↔ ∃ b : Basis (Fin n) (X.presheaf.stalk x) (M x), ⇑b = v := by
  refine ⟨?_, by rintro ⟨b, rfl⟩; exact h.isUnit_volume_basis b⟩
  obtain ⟨b⟩ := h.exists_basis x
  rw [h.volume_basis b, IsUnit.mul_iff, ← b.is_basis_iff_det]
  rintro ⟨_, hi, hs⟩
  exact ⟨Basis.mk hi hs.ge, Basis.coe_mk ..⟩

end VBOfRank

namespace Map

variable {Q : ModSh Y.𝒪} {p : Y ⟶ X}

section

variable {L : X.Line} {K : Y.Line} (u : Map p.map𝒪 L.toMod K.toMod)

def lineScalar (u : Map p.map𝒪 L.toMod K.toMod) : Y.Raw :=
  fun y => (p.map𝒪.isBC_mapLine L).lift u y (1 : Y.presheaf.stalk y)

lemma reg_lineScalar : (K / p.lineMap L).Reg u.lineScalar := by
  rw [div_eq_mul_inv, mul_comm]
  exact fun x => twRegOn_lineCoeff ((p.map𝒪.isBC_mapLine L).lift u) (Set.mem_univ x)

lemma lineScalar_mul_mapOs (y : Y) (a : X.presheaf.stalk (p y)) :
    u.lineScalar y * (p.stalkMap y).hom a = u y a := by
  rw [mul_comm]
  exact (lineCoeff_apply ((p.map𝒪.isBC_mapLine L).lift u) y _).trans
    ((p.map𝒪.isBC_mapLine L).lift_apply u y a)

end

variable (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n)

def detMap (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n) :
    Map p.map𝒪 M.detLine.toMod Q.detLine.toMod :=
  ((u.exterior n).precomp h.detEquiv.symm.toHom).postcomp k.detEquiv.toHom

def jacobian (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n) :
    Y.Raw :=
  (u.detMap h k).lineScalar

lemma reg_jacobian : (Q.detLine / p.lineMap M.detLine).Reg (u.jacobian h k) :=
  (u.detMap h k).reg_lineScalar

lemma volume_comp (y : Y) (v : Fin n → M (p y)) :
    k.volume y (u y ∘ v) =
      u.jacobian h k y * (p.stalkMap y).hom (h.volume (p y) v) := by
  rw [jacobian, lineScalar_mul_mapOs]
  apply congrArg (k.detLinearEquiv y)
  change exteriorPower.ιMulti _ _ _ = Wedge.mapₛₗ _ (u y)
    ((h.detLinearEquiv (p y)).symm (h.detLinearEquiv (p y) (exteriorPower.ιMulti _ _ _)))
  rw [LinearEquiv.symm_apply_apply]
  exact (Wedge.mapₛₗ_wedge (u y) v).symm

lemma isUnit_jacobian_iff (y : Y) :
    IsUnit (u.jacobian h k y) ↔ AbcDConjecture.Transcendence.IsBC ((p.stalkMap y).hom) (u y) := by
  obtain ⟨b⟩ := h.exists_basis (p y)
  refine ((and_iff_left ((h.isUnit_volume_basis b).map ((p.stalkMap y).hom))).symm).trans ?_
  rw [← IsUnit.mul_iff,
    ← u.volume_comp h k, k.isUnit_volume_iff]
  constructor
  · rintro ⟨c, e⟩
    exact AbcDConjecture.Transcendence.IsBC.of_basis b c _ (congrFun e.symm)
  · intro hb
    exact ⟨hb.basis b, funext (hb.basis_apply b)⟩

variable {u}

lemma IsBC.vbOfRank (hu : u.IsBC) (h : M.VBOfRank n) : Q.VBOfRank n :=
  fun _ => hu.isPullOn.freeAt Filter.univ_mem (h _)

lemma IsBC.detLine (hu : u.IsBC) (h : M.VBOfRank n) :
    Q.detLine.Isomorphic (p.lineMap M.detLine) := by
  have k := hu.vbOfRank h
  have : IsUnit (u.jacobian h k) :=
    Pi.isUnit_iff.mpr fun y => (u.isUnit_jacobian_iff h k y).mpr (hu y)
  exact Isomorphic.symm ⟨this.unit, principal_mul_eq_iff.mpr (u.reg_jacobian h k)⟩

end Map

lemma VBOfRank.pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).VBOfRank n :=
  (p.map𝒪.isBC_unitMod M).vbOfRank h

lemma VBOfRank.detLine_pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).detLine.Isomorphic (p.lineMap M.detLine) :=
  (p.map𝒪.isBC_unitMod M).detLine h

end AbcDConjecture.Transcendence.ModSh
