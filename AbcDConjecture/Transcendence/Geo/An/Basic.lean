/-
Copyright (c) 2026 openai/math contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: openai/math contributors
-/
/-
Assembled by AxiomProver.
-/
module

public import AbcDConjecture.Transcendence.Geo.Point.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Order
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Constructions

/-!
# The topology on complex points

We put on `Scheme.pt X ℂ` (for every scheme `X`, considered absolutely) the final topology from
all affine test schemes mapping to X. For an affine test `Sp R` we use the usual topology
of pointwise convergence. Thus functoriality doesn't require any finiteness hypotheses.

In particular we have the relative complex point space `Scheme.Hom.An π s`, the fiber over
`s : Scheme.pt S ℂ` in case of a scheme `π : X ⟶ S`, with its subspace topology.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Topology

namespace AbcDConjecture.AlgebraicGeometry

variable {X Y Z S S' : Scheme.{0}}

namespace Scheme.pt

/-- Pointwise convergence for affine scheme points. -/
abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace (Scheme.pt (Sp R) ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance

/-- The analytic topology on complex points. -/
instance complexTopology : TopologicalSpace (Scheme.pt X ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced (Scheme.Hom.pt g) (affineComplexTopology R)

private theorem isOpen_aux_iff {t : Set (Scheme.pt X ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (Scheme.Hom.pt g ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : Scheme.pt (Sp R) ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] (Scheme.Hom.pt g) from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom

theorem isOpen_complex_iff {t : Set (Scheme.pt X ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (Scheme.Hom.pt g ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]

end Scheme.pt

@[fun_prop]
theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) :
    Continuous (Scheme.Hom.pt f : Scheme.pt X ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : Scheme.Hom.pt f ∘ Scheme.Hom.pt g = (Scheme.Hom.pt (g ≫ f) : Scheme.pt (Sp R) ℂ → _) :=
    funext fun x => (Scheme.pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (g ≫ f)

namespace Sp

variable (R : Type) [CommRing R]

theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : Scheme.pt (Sp R) ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)

theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : Scheme.pt (Sp R) ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous

variable {R}

theorem continuous_point_iff {T : Type*} [TopologicalSpace T] {x : T → Scheme.pt (Sp R) ℂ} :
    Continuous x ↔ ∀ r : R, Continuous (fun t => (x t).toRingHom r) :=
  (isEmbedding_toRingHom R).continuous_iff.trans continuous_pi_iff

theorem continuous_pt_iff {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ} :
    Continuous (fun t => pt (x t)) ↔ ∀ r : R, Continuous (fun t => x t r) := by
  rw [continuous_point_iff]
  simp only [toRingHom_pt]

@[fun_prop]
theorem continuous_pt {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ}
    (h : ∀ r : R, Continuous (fun t => x t r)) : Continuous (fun t => pt (x t)) :=
  continuous_pt_iff.mpr h

end Sp

namespace Scheme.Hom

/-- The analytic space of complex points above `s`. -/
abbrev An (π : X ⟶ S) (s : Scheme.pt S ℂ) : Type :=
  {x : Scheme.pt X ℂ // Scheme.Hom.pt π x = s}

variable (f : X ⟶ Y) {π : X ⟶ S} {s : Scheme.pt S ℂ}

/-- Induced map on analytifications; `an` and `anSq` are common specializations. -/
def anOf {π' : Y ⟶ S'} {s' : Scheme.pt S' ℂ}
    (h : ∀ x : An π s, Scheme.Hom.pt π' (Scheme.Hom.pt f x.1) = s') : An π s → An π' s' :=
  fun x => ⟨Scheme.Hom.pt f x.1, h x⟩

section Square

variable {π' : Y ⟶ S'} {s' : Scheme.pt S' ℂ}
  (h : ∀ x : An π s, Scheme.Hom.pt π' (Scheme.Hom.pt f x.1) = s')

@[simp]
theorem anOf_val (x : An π s) : (anOf f h x).1 = Scheme.Hom.pt f x.1 := rfl

@[fun_prop]
theorem continuous_anOf : Continuous (anOf f h) :=
  ((continuous_pt f).comp continuous_subtype_val).subtype_mk _

variable (k : S ⟶ S') (w : f ≫ π' = π ≫ k) (hs : Scheme.Hom.pt k s = s')

/-- Map on analytifications induced by a commutative square. -/
def anSq (w : f ≫ π' = π ≫ k) (hs : Scheme.Hom.pt k s = s') : An π s → An π' s' :=
  anOf f (fun x => by rw [← Scheme.pt.pt_comp, w, Scheme.pt.pt_comp, x.2, hs])

@[simp]
theorem anSq_val (x : An π s) : (anSq f k w hs x).1 = Scheme.Hom.pt f x.1 := rfl

@[fun_prop]
theorem continuous_anSq : Continuous (anSq f k w hs) :=
  continuous_anOf f _

end Square

section Triangle

variable {π' : Y ⟶ S} (w : f ≫ π' = π)

/-- Map on analytifications for an S-morphism. -/
def an (w : f ≫ π' = π) : An π s → An π' s :=
  anOf f (fun x => by rw [← Scheme.pt.pt_comp, w, x.2])

@[simp]
theorem an_val (x : An π s) : (an f w x).1 = Scheme.Hom.pt f x.1 := rfl

@[fun_prop]
theorem continuous_an : Continuous (an f (s := s) w) :=
  continuous_anOf f _

end Triangle

end Scheme.Hom

end AbcDConjecture.AlgebraicGeometry
