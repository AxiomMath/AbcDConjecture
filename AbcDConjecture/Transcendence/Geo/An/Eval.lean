/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.An.Charts
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Products and base change on complex points

Complex points preserve products and pullbacks as plot spaces. In particular, the analytic
fiber is invariant under base change with a compatible point of the new base, and relative
products induce products on analytic fibers.
-/

@[expose] public noncomputable section

namespace AbcDConjecture

open AbcDConjecture _root_.AlgebraicGeometry
open _root_.CategoryTheory Topology Filter AbcDConjecture.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} {R : Type} [CommRing R] {k : Reg}
    {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

local notation "PA" => AbcDConjecture.Transcendence.Analytic.RegAt

namespace Scheme.pt
open _root_.CategoryTheory.Limits

def prodPair (x : X.pt ℂ) (y : Y.pt ℂ) : (X ⨯ Y).pt ℂ :=
  ⟨prod.lift x.hom y.hom⟩

lemma fst_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.fst (prodPair x y) = x := pt.ext (prod.lift_fst ..)
lemma snd_prodPair (x : X.pt ℂ) (y : Y.pt ℂ) :
    Hom.pt prod.snd (prodPair x y) = y := pt.ext (prod.lift_snd ..)

lemma prodPair_eq (z : (X ⨯ Y).pt ℂ) :
    prodPair (Hom.pt prod.fst z) (Hom.pt prod.snd z) = z :=
  pt.ext (prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..))

private lemma holPair_affine {A : Type} [CommRing A]
    (f : Sp R ⟶ X) (g : Sp A ⟶ Y)
    (w : (Sp R).pt ℂ × (Sp A).pt ℂ) :
    HolAt (fun z => prodPair (f.pt z.1) (g.pt z.2)) w := by
  let V := (Sp R).pt ℂ × (Sp A).pt ℂ
  let H : Subalgebra ℂ (V → ℂ) :=
    { carrier := {p | ∀ z, HolAt p z}
      algebraMap_mem' := fun _ _ => regAt_const
      add_mem' := fun a b z => (a z).add (b z)
      mul_mem' := fun a b z => (a z).mul (b z) }
  let a := (RingHom.pi fun z : V => z.1.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_fst)
  let b := (RingHom.pi fun z : V => z.2.toRingHom).codRestrict H
    (fun r _ => (Sp.regAt_toRingHom_apply _ r).comp regAt_snd)
  let p := prod.lift (Sp.map a ≫ f) (Sp.map b ≫ g)
  let φ (z : V) := (Pi.evalRingHom _ z).comp H.val.toRingHom
  have hφ : HolAt (fun z => Sp.pt (φ z)) w :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (Eventually.of_forall fun z q => q.2 z))
  apply ((p.regAt_pt _).comp hφ).congr (Eventually.of_forall fun z => ?_)
  rw [Function.comp_apply, ← prodPair_eq (p.pt _)]
  unfold p
  rw [← pt_comp, ← pt_comp, prod.lift_fst, prod.lift_snd,
    pt_comp, pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt]
  have ha : (φ z).comp a = z.1.toRingHom := RingHom.ext fun _ => rfl
  have hb : (φ z).comp b = z.2.toRingHom := RingHom.ext fun _ => rfl
  rw [ha,hb,Sp.pt_toRingHom,Sp.pt_toRingHom]

lemma holPair (w : X.pt ℂ × Y.pt ℂ) : HolAt (fun z => prodPair z.1 z.2) w := by
  obtain ⟨x,y⟩ := w
  obtain ⟨R,_,f,_,x,rfl⟩ := exists_affine x
  obtain ⟨A,_,g,_,y,rfl⟩ := exists_affine y
  have : Nonempty ((Sp R).pt ℂ) := ⟨x⟩
  have : Nonempty ((Sp A).pt ℂ) := ⟨y⟩
  exact ((f.ptOpenChart.prod g.ptOpenChart).regAt_comp_iff
    (x := (x,y)) le_rfl ⟨trivial,trivial⟩).mp (holPair_affine f g _)

/-- Absolute product on complex points. -/
def prodHomeomorph (X Y : Scheme.{0}) : (X ⨯ Y).pt ℂ ≃ₜ X.pt ℂ × Y.pt ℂ where
  toFun z := (Hom.pt prod.fst z, Hom.pt prod.snd z)
  invFun w := ⟨prod.lift w.1.hom w.2.hom⟩
  left_inv := prodPair_eq
  right_inv _ := Prod.ext (fst_prodPair _ _) (snd_prodPair _ _)
  continuous_toFun := (Hom.continuous_pt _).prodMk (Hom.continuous_pt _)
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ => (holPair _).continuousAt

end Scheme.pt

open _root_.CategoryTheory.Limits

section Pullback

variable {P : Scheme.{0}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
  (h : IsPullback a b f g)

include h

theorem isImmersion_prod_of_isPullback : IsImmersion (prod.lift a b) := by
  have hd : IsPullback (a ≫ f) (prod.lift a b) (prod.lift (𝟙 S) (𝟙 S)) (prod.map f g) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · simp [h.w]
    · intro _ _ _ _ e
      exact h.hom_ext
        (by simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e)
        (by simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e)
    · intro _ u v e
      have e₁ : (v ≫ prod.fst) ≫ f = u := by
        simpa [prod.lift_fst] using congrArg (· ≫ prod.fst) e.symm
      have e₂ : (v ≫ prod.snd) ≫ g = u := by
        simpa [prod.lift_snd] using congrArg (· ≫ prod.snd) e.symm
      refine ⟨h.lift _ _ (e₁.trans e₂.symm), ?_, ?_⟩
      · rw [← Category.assoc, h.lift_fst, e₁]
      · apply prod.hom_ext <;> simp
  exact MorphismProperty.of_isPullback (P := @IsImmersion) hd inferInstance

open Scheme

theorem _root_.AbcDConjecture.CategoryTheory.IsPullback.isEmbedding_pt :
    IsEmbedding (fun z : P.pt ℂ => (a.pt z, b.pt z)) := by
  have := isImmersion_prod_of_isPullback h
  have e : (pt.prodHomeomorph X Y) ∘ (prod.lift a b).pt =
      (fun z => (a.pt z, b.pt z)) := by
    funext z
    change (Hom.pt prod.fst _, Hom.pt prod.snd _) = _
    rw [← pt.pt_comp, ← pt.pt_comp, prod.lift_fst, prod.lift_snd]
  rw [← e]
  exact (pt.prodHomeomorph X Y).isEmbedding.comp (prod.lift a b).isEmbedding_pt

theorem _root_.AbcDConjecture.CategoryTheory.IsPullback.range_pt :
    Set.range (fun z : P.pt ℂ => (a.pt z, b.pt z)) =
      {p | f.pt p.1 = g.pt p.2} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact (pt.pt_comp _ _ _).symm.trans (by rw [h.w]; exact pt.pt_comp _ _ _)
  · intro hp
    exact ⟨⟨h.lift p.1.hom p.2.hom (congrArg pt.hom hp)⟩,
      Prod.ext (pt.ext (h.lift_fst ..)) (pt.ext (h.lift_snd ..))⟩

variable {y : Y.pt ℂ} {s : S.pt ℂ} (e : g.pt y = s)

end Pullback
end AlgebraicGeometry

end AbcDConjecture
