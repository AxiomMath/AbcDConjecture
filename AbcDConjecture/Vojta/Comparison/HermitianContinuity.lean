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
public import AbcDConjecture.Transcendence.Geo.An.Basic
public import AbcDConjecture.Transcendence.Geo.Point.Local
import AbcDConjecture.Transcendence.Geo.An.LocMap
import AbcDConjecture.Transcendence.Geo.An.Function
import AbcDConjecture.Transcendence.Geo.Proj.UnitOpen
import Mathlib.NumberTheory.NumberField.Basic

/-! # The complex continuity tests in a framed presentation

The scheme-theoretic Hermitian scale is continuous on the complex points in every regular unit
frame. Conversely a scale passing this test gives a Hermitian metric in the chosen coordinates.
This compares the actual affine ring-map tests over each embedding of the number field.
-/

open AlgebraicGeometry CategoryTheory Topology
open AbcDConjecture.AlgebraicGeometry (Sp)
open AbcDConjecture.AlgebraicGeometry.Scheme (Line Raw pt)
open AbcDConjecture.AlgebraicGeometry.Scheme.Hom (continuous_pt isOpenEmbedding_pt)
open AbcDConjecture.AlgebraicGeometry.Scheme.pt (continuous_support mem_range_pt_iff eval_congr)
open AbcDConjecture.AlgebraicGeometry.Sp (pt_toRingHom isEmbedding_toRingHom)

namespace AbcDConjecture.Vojta.Comparison

open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} {π : X ⟶ Spec (.of k)}
variable {L : Line X} {M : X.Modules}

noncomputable section

local instance (R : Type) [CommRing R] : TopologicalSpace (R →+* ℂ) :=
  .induced (fun p => (p : R → ℂ)) inferInstance

private lemma chart_out {R : Type} [CommRing R] : Continuous (fun x : pt (Sp R) ℂ => x.toRingHom) :=
  continuous_induced_rng.mpr (isEmbedding_toRingHom R).continuous

private lemma chart_in {R : Type} [CommRing R] :
    Continuous (fun p : R →+* ℂ => AbcDConjecture.AlgebraicGeometry.Sp.pt p) :=
  AbcDConjecture.AlgebraicGeometry.Sp.continuous_pt fun r =>
    (continuous_apply r).comp continuous_induced_dom

private lemma chart_test (π : X ⟶ Spec (.of k)) (U : X.Opens) (f : pt X ℂ → ℝ)
    (h : ∀ (R : Type) [CommRing R] (i : Spec (.of R) ⟶ X) [IsOpenImmersion i], (∀ y, i y ∈ U) →
      ∀ σ, ContinuousOn (fun p => AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt i
        (AbcDConjecture.AlgebraicGeometry.Sp.pt p) |> f)
        {p | (Spec.map (CommRingCat.ofHom p) ≫ i) ≫ π = σ}) :
    ContinuousOn f {x | x.support ∈ U} := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  obtain ⟨V, a, hx', s⟩ := exists_isAffineOpen_mem_and_subset (show x.support ∈ U from hx)
  let R := Γ(X, V)
  let i : Spec (.of R) ⟶ X := a.fromSpec
  have hi : Set.range i = V := a.range_fromSpec
  obtain ⟨y, rfl⟩ := (mem_range_pt_iff i x).mpr (hi.symm ▸ hx')
  apply (isOpenEmbedding_pt i).continuousAt_iff.mp
  let g := i ≫ π
  let S := {z | AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt g z =
    AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt g y}
  specialize h R i (fun w => s (hi.le (Set.mem_range_self _)))
    (AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt g y).hom
  have hc : ContinuousOn (f ∘ AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt i) S := by
    refine (h.comp chart_out.continuousOn ?_).congr (fun z _ => ?_)
    · intro z hz
      change ((AbcDConjecture.AlgebraicGeometry.Sp.pt z.toRingHom).hom ≫ i) ≫ π = _
      rw [pt_toRingHom, Category.assoc]
      exact congrArg pt.hom hz
    · simp only [Function.comp_apply, pt_toRingHom]
  have : Finite (pt (Sp k) ℂ) := Finite.of_equiv _ AbcDConjecture.AlgebraicGeometry.Sp.ptEquiv.symm
  have : T2Space (pt (Sp k) ℂ) := (isEmbedding_toRingHom k).t2Space
  have ho : IsOpen S := (isOpen_discrete {_}).preimage (continuous_pt g)
  exact (hc y rfl).continuousAt (ho.mem_nhds rfl)

/-- Passing the affine tests on each embedding of `k` implies continuous norms in any
regular raw unit frame near the given complex point. -/
public lemma hermitian_raw_continuous (e : M ≅ sheaf L) (H : Hermitian π (coord e))
    {x : pt X ℂ} {r : Raw X} (hr : L.RegAt x.support r) (hu : IsUnit (r x.support)) :
    ContinuousAt (fun y : pt X ℂ => H.scale y.hom * ‖y.eval r‖) x := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hr.eventually.and (hr.eventually_isUnit hu))
  let V : X.Opens := ⟨U, ho⟩
  obtain ⟨s, hs⟩ := lift_section e (U := V) (r := r) (fun _ hy => (hU hy).1)
  have frame (z : X) (hz : z ∈ V) : Generates M s z hz := by
    rw [raw_generates e, hs z hz]
    exact (hU hz).2
  apply ContinuousOn.continuousAt (s := {y : pt X ℂ | y.support ∈ V}) _
    ((ho.preimage continuous_support).mem_nhds hx)
  refine chart_test π V _ fun R _ i _ hi σ => ?_
  refine (H.continuous V s frame R i hi σ).congr fun p _ => ?_
  let y := AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt i
    (AbcDConjecture.AlgebraicGeometry.Sp.pt p)
  have hy : y.support ∈ V := hi _
  change H.scale y.hom * ‖y.eval r‖ = H.scale y.hom * ‖value _ _ y.hom _‖
  rw [← eval_congr y (hs _ hy)]
  exact congrArg (fun z : ℂ => H.scale y.hom * ‖z‖)
    (congrArg y.evalOs (raw_coord e s _ hy).symm)

/-- A positive conjugation-invariant scale continuous in regular raw unit frames satisfies
the ring-map continuity test of `Vojta.Hermitian` in the corresponding stalk coordinates. -/
@[expose] public def hermitianOfScale (π : X ⟶ Spec (.of k)) (e : M ≅ sheaf L)
    (c : pt X ℂ → ℝ) (hc : ∀ x, 0 < c x)
    (hstar : ∀ x, c (x.map (starRingEnd ℂ)) = c x)
    (hcont : ∀ (x : pt X ℂ) (r : Raw X), L.RegAt x.support r → IsUnit (r x.support) →
      ContinuousAt (fun y : pt X ℂ => c y * ‖y.eval r‖) x) : Hermitian π (coord e) where
  scale x := c ⟨x⟩
  pos x := hc ⟨x⟩
  conj x := hstar ⟨x⟩
  continuous U s frame R _ i _ hi σ := by
    let a : pt (Sp R) ℂ → pt X ℂ := AbcDConjecture.AlgebraicGeometry.Scheme.Hom.pt i
    let t := fun y : pt X ℂ => c y * ‖y.eval (raw e s)‖
    have ht : ContinuousOn t {y : pt X ℂ | y.support ∈ U} := fun y hy =>
      (hcont y (raw e s) (raw_regOn e s hy) ((raw_generates e s _ hy).mp
        (frame _ hy))).continuousWithinAt
    refine (ht.comp ((continuous_pt i).comp chart_in).continuousOn
      (fun p _ => hi _)).congr fun p _ => ?_
    let y := a (AbcDConjecture.AlgebraicGeometry.Sp.pt p)
    have hy : y.support ∈ U := hi _
    change c y * ‖value _ s y.hom _‖ = c y * ‖y.eval (raw e s)‖
    exact congrArg (fun z : ℂ => c y * ‖z‖) (congrArg y.evalOs (raw_coord e s y.support hy))

end

end AbcDConjecture.Vojta.Comparison
