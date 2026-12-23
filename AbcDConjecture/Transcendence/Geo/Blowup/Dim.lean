/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Blowup.Smooth
public import AbcDConjecture.Transcendence.Geo.Smooth.Closed

/-! # Relative dimension of blowup in smooth setting -/

public section

open AbcDConjecture _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.IdealSheafData
open CategoryTheory

namespace AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

universe u

variable {X Y E S : Scheme.{u}} {f : X ⟶ S} {p : Y ⟶ X} {I : X.IdealSheafData}

private lemma range_sum {ι κ R : Type*} (a : ι → R) (b : κ → R) :
    Set.range (fun i : Set.range Sum.inl => Sum.elim a b i.val) = Set.range a := by
  ext x
  constructor
  · rintro ⟨⟨_,i,rfl⟩, rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨⟨_,i,rfl⟩,rfl⟩

lemma rdim (b : I.IsBlowup p) (hs : f.SmoothIdeal I)
    (y : Y) (hf : f.SmoothAt (p y)) :
    (p ≫ f).rdim y = f.rdim (p y) := by
  by_cases h : p y ∈ I.support
  · obtain ⟨ι,_,z,hz,e⟩ := hs.coord (p y) h
    obtain ⟨t,hc⟩ := hz.exists_chart
    rw [← range_sum z t] at e
    obtain ⟨_,_,_,_,hc',_⟩ := b.exists_chart y (hs.fg.fgAt _) hc e
    exact hc'.rdim_eq.trans hc.rdim_eq.symm
  · have he := b.etaleAt h
    rw [he.smoothAt.rdim_comp hf, he.rdim, zero_add]

end AbcDConjecture.AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup
